#!/usr/bin/env python3
"""Check store locking against the native CLI without connecting to a network."""
import fcntl
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / 'build/leansol'
KEY = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'


def check(args, text):
    result = subprocess.run([str(BINARY), *args], cwd=ROOT, capture_output=True,
                            text=True, timeout=15)
    if result.returncode == 0 or text not in result.stdout + result.stderr:
        raise AssertionError(f'{args}: expected {text!r}\n{result.stdout}\n{result.stderr}')


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        store = root / 'state'
        replay = store / 'replay'
        replay.mkdir(parents=True)
        blocks = root / 'blocks'
        blocks.mkdir()
        marker = store / 'state.json'
        marker.write_text('unchanged\n')
        fixture = root / 'fixture.tar.zst'
        shutil.copyfile(next((ROOT / 'tests/snapshots').glob('snapshot-*.tar.zst')), fixture)
        account = ['account', KEY, '--accounts', str(store)]
        execute = ['replay', '--state', str(store), '--blocks', str(blocks), '--live']
        load = ['snapshot', '--file', str(fixture), '--accounts', str(store), '--workers', '1', '--replace']
        root_fd = os.open(store, os.O_RDONLY | os.O_DIRECTORY)
        replay_fd = os.open(replay, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(root_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            check(account, 'cannot lock snapshot store')
            check(execute, 'cannot lock snapshot store')
            print('ok exclusive snapshot lock excludes readers and replay')
            fcntl.flock(root_fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
            check(account, 'state.json is not readable')
            check(load, 'cannot lock snapshot store')
            print('ok shared snapshot lock permits reading and excludes replacement')
            fcntl.flock(replay_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            check(execute, 'cannot lock replay store')
            check([*execute[:-1], '--resume'], 'cannot lock replay store')
            print('ok concurrent replay writers refused')
            fcntl.flock(replay_fd, fcntl.LOCK_UN)
            check(execute, 'holds no store this version can read')
            print('ok replay lock released')
            assert marker.read_text() == 'unchanged\n'
            assert list(replay.iterdir()) == []
            print('ok rejected processes leave state unchanged')
        finally:
            os.close(replay_fd)
            os.close(root_fd)


if __name__ == '__main__':
    main()
