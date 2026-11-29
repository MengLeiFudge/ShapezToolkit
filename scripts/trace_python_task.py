"""运行 Python 任务并定时记录线程栈。"""

import argparse
import faulthandler
import math
import os
import runpy
import sys
from contextlib import nullcontext
from datetime import datetime
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(
        description='执行 Python 脚本或模块，定时输出所有 Python 线程的调用栈',
        usage='%(prog)s [--interval 秒] [--log 文件] -- [-m 模块 | 脚本.py] [任务参数 ...]',
    )
    parser.add_argument('--interval', type=float, default=30, help='两次栈输出的间隔，默认 30 秒')
    parser.add_argument('--log', type=Path, help='追加写入栈日志，默认输出到标准错误')
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command[:1] == ['--']:
        command = command[1:]
    if not math.isfinite(args.interval) or args.interval < 1:
        parser.error('--interval 须为至少 1 秒的有限数值')
    if not command or (command[0] == '-m' and len(command) < 2):
        parser.error('请在 -- 后提供脚本路径，或提供 -m 模块名')

    module = command[0] == '-m'
    entry, *params = command[1:] if module else command
    path = None if module else Path(entry).resolve()
    if path is not None and not path.is_file():
        parser.error(f'脚本不存在或不是文件 {path}')

    sys.argv[:] = [entry, *params]
    sys.path[0] = str(Path.cwd() if path is None else path.parent)
    with args.log.open('a', encoding='utf-8') if args.log else nullcontext(sys.stderr) as log:
        print(f'{datetime.now().isoformat(timespec="seconds")} PID {os.getpid()} {entry}', file=log, flush=True)
        faulthandler.dump_traceback_later(args.interval, repeat=True, file=log)
        try:
            if path is None:
                runpy.run_module(entry, run_name='__main__', alter_sys=True)
            else:
                runpy.run_path(str(path), run_name='__main__')
        finally:
            faulthandler.cancel_dump_traceback_later()


if __name__ == '__main__':
    main()
