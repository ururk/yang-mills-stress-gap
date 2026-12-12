"""Build remaining local Lean modules in dependency order in the clean build."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys


def compile_one(module):
    print("Compiling", module, flush=True)
    subprocess.run([*sys.argv[1:], "-o", module + ".olean", module + ".lean"], check=True)


if __name__ == "__main__":
    # check.sh has already built the pinned interfaces and the earlier reductions.
    paths = {p.stem: p for p in Path(".").glob("*.lean")
             if p.stem != "Audit" and not p.with_suffix(".olean").exists()}
    deps = {m: set(re.findall(r"^import (\S+)", p.read_text(), re.M)) & paths.keys()
            for m, p in paths.items()}
    order = TopologicalSorter(deps)
    order.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=4) as workers:
        while order.is_active():
            for m in order.get_ready():
                pending[workers.submit(compile_one, m)] = m
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                order.done(pending.pop(job))
