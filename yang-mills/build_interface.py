"""Compile just the modules imported by YangMills.Existence."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

jobs = {}

def build(module, pool):
    if module in jobs:
        return jobs[module]
    if not module.startswith('YangMills.'):
        raise ValueError(module)
    path = Path(module.replace('.', '/') + '.lean')
    dependencies = [build(m, pool) for m in re.findall(r'^import (\S+)', path.read_text(), re.M)
                    if not m.startswith('Mathlib')]
    def compile_one():
        for dep in dependencies:
            dep.result()
        print('Compiling', path, flush=True)
        subprocess.run([*sys.argv[1:], '-o', str(path.with_suffix('.olean')), str(path)], check=True)
    jobs[module] = pool.submit(compile_one)
    return jobs[module]

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=4) as workers:
        build('YangMills.Existence', workers).result()
