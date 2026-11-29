#!/usr/bin/env python3
"""Exercise runner deadlines offline, with deterministic stand-in executables."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def executable(path, script):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('#!/bin/sh\n' + script + '\n')
    path.chmod(0o755)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'tests/expected').mkdir(parents=True)
        shutil.copy2(Path(__file__).with_name('run.sh'), root / 'tests/run.sh')
        (root / 'tests/sample.lean').touch()
        (root / 'tests/expected/sample.txt').write_text('expected\n')
        executable(root / 'build/leanc', '''if [ "$MODE" = compile ]; then sleep 10; fi
while [ "$#" -gt 0 ]; do
  if [ "$1" = -o ]; then
    shift
    cat > "$1" <<'END'
#!/bin/sh
printf 'expected\\n'
if [ "$MODE" = native ]; then sleep 10; fi
END
    chmod +x "$1"
    exit 0
  fi
  shift
done
exit 1''')
        executable(root / 'bin/lake', '''printf 'expected\\n'
if [ "$MODE" = oracle ]; then sleep 10; fi''')
        env = dict(os.environ, PATH=str(root / 'bin') + os.pathsep + os.environ['PATH'],
                   TEST_TIMEOUT_SECONDS='1', LEAN_TIMEOUT_SECONDS='1')
        for mode in ('ok', 'compile', 'native', 'oracle', 'invalid'):
            run_env = dict(env, MODE=mode)
            if mode == 'invalid':
                run_env['TEST_TIMEOUT_SECONDS'] = '0'
            result = subprocess.run(['sh', 'tests/run.sh', '--oracle'], cwd=root,
                                    env=run_env, capture_output=True, text=True, timeout=8)
            if (result.returncode == 0) != (mode == 'ok'):
                raise AssertionError(f'{mode}: {result.returncode}\n{result.stdout}\n{result.stderr}')
            if mode != 'invalid' and ('1 passed, 0 failed' if mode == 'ok' else '0 passed, 1 failed') not in result.stdout:
                raise AssertionError(f'{mode}: unexpected summary\n{result.stdout}')
            print(f'ok runner deadline: {mode}')


if __name__ == '__main__':
    main()
