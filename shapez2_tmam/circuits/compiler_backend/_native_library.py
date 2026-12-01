"""定位可选的原生布线和回放库。"""

import sys
from ctypes import PyDLL
from functools import cache
from os import environ
from pathlib import Path


@cache
def _load(path):
    try:
        return PyDLL(str(path))
    except OSError:
        return None


def native_library():
    if environ.get('SHAPEZ_PURE_PYTHON') == '1':
        return None
    for name in ('SHAPEZ_NATIVE_LIBRARY', 'SHAPEZ_ROUTER_LIBRARY'):
        path = environ.get(name)
        if path and (library := _load(Path(path).resolve())) is not None:
            return library
    filename = {'win32': 'shapez_native.dll', 'darwin': 'libshapez_native.dylib'}.get(
        sys.platform, 'libshapez_native.so')
    return _load(Path(__file__).resolve().parents[3] / '.codex' / 'tmp' / filename)
