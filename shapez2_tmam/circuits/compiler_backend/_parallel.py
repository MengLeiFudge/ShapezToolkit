"""Windows 上的 P 核预算及有序进程映射。"""

import multiprocessing
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
from ctypes import POINTER, Structure, byref, c_size_t, c_uint16, c_uint32, c_void_p, create_string_buffer, sizeof
from dataclasses import dataclass
from struct import unpack_from

_BELOW_NORMAL = 0x4000
_active = None


@dataclass(frozen=True)
class Core:
    efficiency: int
    masks: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Budget:
    cores: tuple[Core, ...]
    group: int
    mask: int
    available_performance: int
    reserved_performance: int
    workers: int


class _GroupAffinity(Structure):
    _fields_ = [('mask', c_size_t), ('group', c_uint16), ('reserved', c_uint16 * 3)]


def _kernel():
    from ctypes import WinDLL

    kernel = WinDLL('kernel32', use_last_error=True)
    api = (
        ('GetCurrentProcess', c_void_p), ('GetCurrentThread', c_void_p),
        ('GetLogicalProcessorInformationEx', c_uint32, c_uint32, c_void_p, POINTER(c_uint32)),
        ('GetThreadGroupAffinity', c_uint32, c_void_p, POINTER(_GroupAffinity)),
        ('GetProcessAffinityMask', c_uint32, c_void_p, POINTER(c_size_t), POINTER(c_size_t)),
        ('SetProcessAffinityMask', c_uint32, c_void_p, c_size_t),
        ('GetPriorityClass', c_uint32, c_void_p), ('SetPriorityClass', c_uint32, c_void_p, c_uint32),
    )
    for name, result, *args in api:
        function = getattr(kernel, name)
        function.restype = result
        function.argtypes = tuple(args)
    return kernel


def _windows_error():
    from ctypes import WinError

    return WinError()


def _cores(kernel):
    size = c_uint32()
    # RelationProcessorCore 为 0。首次调用取得可变长度记录的缓冲区大小。
    kernel.GetLogicalProcessorInformationEx(0, None, byref(size))
    if not size.value:
        raise _windows_error()
    data = create_string_buffer(size.value)
    if not kernel.GetLogicalProcessorInformationEx(0, data, byref(size)):
        raise _windows_error()
    cores, pos = [], 0
    while pos < size.value:
        relation, stride = unpack_from('<II', data, pos)
        count, = unpack_from('<H', data, pos + 30)
        if relation != 0 or stride < 32 + count * sizeof(_GroupAffinity) or pos + stride > size.value:
            raise RuntimeError('Windows 返回了无法识别的处理器核心记录')
        masks = []
        for i in range(count):
            affinity = _GroupAffinity.from_buffer_copy(data, pos + 32 + i * sizeof(_GroupAffinity))
            masks.append((affinity.group, affinity.mask))
        cores.append(Core(data[pos + 9][0], tuple(masks)))
        pos += stride
    return tuple(cores)


def _worker_limit():
    value = os.environ.get('SHAPEZ_WORKERS', 'auto')
    if value == 'auto':
        return None
    if not value.isascii() or not value.isdecimal() or int(value) < 1:
        raise ValueError('SHAPEZ_WORKERS 须为 auto 或正整数')
    return int(value)


def budget():
    limit = _worker_limit()
    if sys.platform != 'win32':
        return Budget((), 0, 0, 0, 0, 1)
    kernel = _kernel()
    cores = _cores(kernel)
    group, allowed = _GroupAffinity(), c_size_t()
    system = c_size_t()
    if not kernel.GetThreadGroupAffinity(kernel.GetCurrentThread(), byref(group)):
        raise _windows_error()
    if not kernel.GetProcessAffinityMask(kernel.GetCurrentProcess(), byref(allowed), byref(system)) or not allowed.value:
        raise RuntimeError('无法取得当前 Windows 处理器组的进程亲和度')
    fastest = max(core.efficiency for core in cores)
    performance = [mask & allowed.value for core in cores if core.efficiency == fastest
                   for number, mask in core.masks if number == group.group and mask & allowed.value]
    # 子池已有父进程限定的掩码和预算。重复保留会让每层调用进一步缩小预算。
    nested = os.environ.get('SHAPEZ_POOL_WORKER') == '1'
    reserve = 0 if nested else max(1, (len(performance) + 4) // 5)
    selected = performance[:len(performance) - reserve] if len(performance) > reserve else ()
    if not selected:
        raise RuntimeError('当前 Windows 处理器组没有可用 P 核，无法同时保留桌面余量')
    workers = min(len(selected), limit or len(selected), 61)  # Windows 进程池等待句柄上限
    return Budget(cores, group.group, sum(selected), len(performance), reserve, workers)


def _schedule(mask):
    if not mask:
        return
    kernel = _kernel()
    process = kernel.GetCurrentProcess()
    if not kernel.SetPriorityClass(process, _BELOW_NORMAL) or not kernel.SetProcessAffinityMask(process, mask):
        raise _windows_error()


def _initialize_worker(mask):
    _schedule(mask)
    os.environ['SHAPEZ_WORKERS'] = '1'
    os.environ['SHAPEZ_POOL_WORKER'] = '1'


@contextmanager
def compute_scope():
    global _active
    if _active is not None:
        yield _active
        return
    plan = budget()
    previous = None
    if plan.mask:
        kernel = _kernel()
        process = kernel.GetCurrentProcess()
        allowed, system = c_size_t(), c_size_t()
        priority = kernel.GetPriorityClass(process)
        if not priority or not kernel.GetProcessAffinityMask(process, byref(allowed), byref(system)):
            raise _windows_error()
        previous = kernel, process, allowed.value, priority
    try:
        _schedule(plan.mask)
        _active = plan
        yield plan
    finally:
        _active = None
        if previous is not None:
            kernel, process, allowed, priority = previous
            restored_mask = kernel.SetProcessAffinityMask(process, allowed)
            restored_priority = kernel.SetPriorityClass(process, priority)
            if not restored_mask or not restored_priority:
                raise _windows_error()


def ordered_map(function, tasks):
    """同一作业内分派独立试次，池退出后按输入顺序交回结果。"""
    tasks = tuple(tasks)
    if not tasks:
        return []
    with compute_scope() as plan:
        count = min(plan.workers, len(tasks))
        if count == 1:
            return list(map(function, tasks))
        with ProcessPoolExecutor(count, mp_context=multiprocessing.get_context('spawn'),
                                 initializer=_initialize_worker, initargs=(plan.mask,)) as pool:
            return list(pool.map(function, tasks))
