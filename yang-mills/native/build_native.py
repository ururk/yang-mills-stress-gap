"""Stage pinned sources and compile the optional extension in an empty directory."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LOCAL = ("NativeSigned", "NativeInsert", "NativeFinal", "NativeAdmissible", "NativeMatched")
IMPORT = re.compile(r"^(?:public )?import\s+(\S+)", re.M)


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def read_pins():
    pins = {}
    for line in (HERE / "original.sha256").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        p = Path(name)
        check(p.suffix == ".lean" and not p.is_absolute() and ".." not in p.parts,
              f"Invalid source path {name}")
        check(name not in pins and re.fullmatch("[0-9a-f]{64}", digest), f"Bad pin for {name}")
        pins[name] = digest
    check(len(pins) == 406, "Expected 406 pinned modules")
    ports = json.loads((HERE / "port.json").read_text())
    check(ports.keys() <= pins.keys(), "Port refers to an unpinned module")
    return pins, ports


def apply_port(name, data, port):
    # All half-open ranges are zero-based line offsets in the original file.
    lines = data.decode("utf-8").splitlines(keepends=True)
    result = []
    start = 0
    for i, j, old, new in port["edits"]:
        check(start <= i <= j <= len(lines) and "".join(lines[i:j]) == old,
              f"Unexpected text or range in {name} [{i}:{j}]")
        result.extend(lines[start:i])
        result.append(new)
        start = j
    result.extend(lines[start:])
    return "".join(result).encode("utf-8")


def stage(mode, base, source):
    pins, ports = read_pins()
    for mod in ["YangMills/Existence", "CountPressure", "DualTarget", "DualSlices"]:
        check((base / (mod + ".olean")).is_file(), f"Incomplete base build, missing {mod}")
    # Lean resolves a whole top-level module directory in one search root.
    # Keep existing public interface modules alongside the new YangMills files.
    for obj in (base / "YangMills").rglob("*.olean"):
        dest = obj.relative_to(base)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(obj, dest)
    modules = {}
    for name, digest in pins.items():
        path = Path(name)
        data = (source / name).read_bytes()
        if mode == "full":
            check(sha256(data).hexdigest() == digest, f"Original SHA-256 mismatch: {name}")
            if name in ports:
                data = apply_port(name, data, ports[name])
        expected = ports[name]["sha256"] if name in ports else digest
        check(sha256(data).hexdigest() == expected, f"Ported SHA-256 mismatch: {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        obj = path.with_suffix(".olean")
        check(not obj.exists(), f"Module also present in base: {name}")
        if mode == "local":
            shutil.copyfile(source / obj, obj)
        modules[".".join(path.with_suffix("").parts)] = path
    print(f"Checked {len(pins)} upstream modules, including {len(ports)} ported files", flush=True)
    return modules


def compile_one(path, options):
    output = path.with_suffix(".olean")
    log = path.with_suffix(".log")
    cmd = ["lean", "-j", "2", *options, "-o", str(output), str(path)]
    with log.open("wb") as f:
        result = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT)
    if result.returncode or not output.is_file():
        raise SystemExit(f"Failed to compile {path}\n{log.read_text()}")


def compile_upstream(modules):
    jobs = int(os.getenv("NATIVE_JOBS", "4"))
    check(jobs >= 1, "NATIVE_JOBS must be positive")
    options = ["-DmaxHeartbeats=0", "-DmaxRecDepth=4096"]
    deps = {m: set(IMPORT.findall(p.read_text())) & modules.keys() for m, p in modules.items()}
    pending = set(modules)
    done = set()
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready = sorted(m for m in pending if deps[m] <= done)
            for m in ready[:jobs - len(active)]:
                pending.remove(m)
                active[pool.submit(compile_one, modules[m], options)] = m
            check(active, "Cyclic dependency among upstream modules")
            for result in wait(active, return_when=FIRST_COMPLETED).done:
                result.result()
                m = active.pop(result)
                done.add(m)
                print(f"[{len(done)}/{len(modules)}] {m}", flush=True)


def main(mode, base, source):
    check(mode in ("full", "local"), "Unknown build mode")
    check(not any(Path.cwd().iterdir()), "Run check.sh to create a fresh build directory")
    modules = stage(mode, Path(base), Path(source))
    if mode == "full":
        compile_upstream(modules)
    else:
        print("Local check uses trusted prebuilt upstream .oleans", flush=True)
    for name in (*LOCAL, "AuditNative", "ReplayNative"):
        p = Path(name + ".lean")
        shutil.copyfile(HERE / p, p)
        if name in LOCAL:
            print(f"Compiling {name}", flush=True)
            compile_one(p, ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])


if __name__ == "__main__":
    main(*sys.argv[1:])
