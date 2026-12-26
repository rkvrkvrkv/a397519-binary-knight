"""Mutation tests for the standalone decoder. Pass its path as the argument."""
from pathlib import Path
import subprocess
import sys
import tempfile


def reject(n, d, lines, error):
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp, 'changed.txt')
        path.write_text(''.join(lines))
        run = subprocess.run([sys.argv[1], str(n), str(d), str(path)],
                             capture_output=True, text=True)
        if run.returncode != 1 or error not in run.stderr:
            raise RuntimeError(run.stdout + run.stderr)
        print(run.stderr.strip())


def main():
    lines = Path('Petrov-10-3.txt').read_text().splitlines(True)
    reject(10, 3, lines[4:], 'missing roots')
    reject(10, 3, lines + lines[:4], 'unknown or duplicate root')
    reject(10, 3, lines[:3], 'truncated proof')
    with Path('Petrov-11-4.txt').open() as f:
        root, state, first = (next(f) for i in range(3))
    one = state.rsplit(' ', 1)[0] + ' -1\n'
    reject(11, 4, [root, one, first], 'still allow a pairing assignment')
    reject(11, 4, [root, one, first.strip() + ' ' + first], 'shared column')
    print('negative controls=5 PASS')


if __name__ == '__main__':
    main()
