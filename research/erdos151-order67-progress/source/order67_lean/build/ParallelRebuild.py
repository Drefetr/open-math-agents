#!/usr/bin/env python3
"""Parallel, manifest-compatible continuation of Order67G11Rebuild.py.

This wrapper does not change the frozen source snapshot, Lean options,
search path, per-module invocation, dependency keys, per-module logs, or
manifest schema.  It only schedules independent modules concurrently
(default: 4 local Lean processes), and the unchanged Order67G11Evidence.py
validates every key, object hash and log hash afterward.
"""
import argparse
import concurrent.futures
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import Order67G11Rebuild as base  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--revision", default="HEAD")
    ap.add_argument("--lean", type=Path, default=base.OMA / "toolchain" / "bin" /
                    ("lean.exe" if os.name == "nt" else "lean"))
    ap.add_argument("--formal", type=Path, default=base.OMA / "formal-conjectures")
    ap.add_argument("--reductions", type=Path,
                    help="Directory containing OMAReductions/ from the verification archive")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--target", default="Order67G11Audit")
    ap.add_argument("--resume", action="store_true",
                    help="Reuse successful steps only if all inputs and output still match")
    ap.add_argument("--jobs", type=int, default=4,
                    help="Maximum concurrent Lean processes (each still runs with -j1)")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")

    rev = base.git("rev-parse", "--verify", args.revision + "^{commit}").decode().strip()
    lean, formal = args.lean.resolve(), args.formal.resolve()
    version = subprocess.check_output([str(lean), "--version"]).decode().strip()
    sources, imports = base.snapshot(rev, (args.reductions or formal).resolve(), args.target)
    print(rev, version, len(sources), "sources", flush=True)

    out_dir = (args.out or base.ROOT / ".local" / ("g11-build-" + rev[:12])).resolve()
    src, obj, logs = [out_dir / x for x in ("src", "obj", "logs")]
    if out_dir.exists() and any(out_dir.iterdir()) and not args.resume:
        ap.error("Choose an empty output directory, or use --resume for a checked continuation.")
    for directory in (src, obj, logs):
        directory.mkdir(parents=True, exist_ok=True)

    lake = formal / ".lake"
    package_dirs = [x / ".lake/build/lib/lean" for x in sorted((lake / "packages").iterdir())]
    paths = [obj, lake / "build/lib/lean", *(x for x in package_dirs if x.is_dir())]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    official = paths[1] / "FormalConjectures/ErdosProblems/151.olean"
    manifest = {
        "revision": rev, "target": args.target, "version": version,
        "formal_revision": base.git("rev-parse", "HEAD", root=formal).decode().strip(),
        "official_problem_sha256": base.digest(official.read_bytes()),
        "mathlib_sha256": base.digest((lake / "packages/mathlib/.lake/build/lib/lean/Mathlib.olean").read_bytes()),
        "options": ["-j1", "-s65536"], "modules": {},
    }
    base_key = base.digest(json.dumps({k: v for k, v in manifest.items()
                                      if k not in ("revision", "target", "modules")}, sort_keys=True).encode())
    order = list(sources)
    index = {name: i for i, name in enumerate(order)}
    keys = {}
    for name, (_, data) in sources.items():
        keys[name] = base.digest((base_key + name + base.digest(data) + "".join(
            keys[d] for d in imports[name])).encode())

    oldfile = out_dir / "manifest.json"
    old = json.loads(oldfile.read_bytes())["modules"] if args.resume and oldfile.exists() else {}

    def record():
        temp = out_dir / "manifest.tmp"
        combined = {k: v for k, v in old.items() if k in sources}
        combined.update(manifest["modules"])
        ordered = {name: combined[name] for name in order if name in combined}
        temp.write_text(json.dumps({**manifest, "modules": ordered}, indent=2, ensure_ascii=False)
                        + "\n", encoding="utf8")
        for attempt in range(60):
            try:
                temp.replace(oldfile)
                break
            except PermissionError:
                if attempt == 59:
                    raise
                time.sleep(0.25)

    for name, (rel, data) in sources.items():
        path = src / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        out = (obj / rel).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)

    completed = set()
    for name in order:
        rel, _ = sources[name]
        path = src / rel
        out = (obj / rel).with_suffix(".olean")
        log = logs / (name + ".log")
        entry = old.get(name, {})
        if (entry.get("key") == keys[name] and entry.get("returncode") == 0
                and out.is_file() and base.digest(out.read_bytes()) == entry.get("object")
                and log.is_file() and base.digest(log.read_bytes()) == entry.get("log")):
            manifest["modules"][name] = entry
            completed.add(name)
    if completed:
        print(f"verified {len(completed)} earlier modules", flush=True)
        record()

    dependents = {name: [] for name in order}
    remaining_deps = {}
    for name in order:
        count = 0
        for dep in imports[name]:
            dependents[dep].append(name)
            if dep not in completed:
                count += 1
        if name not in completed:
            remaining_deps[name] = count

    ready = [(index[name], name) for name in order if name in remaining_deps and remaining_deps[name] == 0]
    heapq.heapify(ready)
    remaining = len(remaining_deps)
    done = 0

    def compile_one(name):
        rel, data = sources[name]
        path = src / rel
        out = (obj / rel).with_suffix(".olean")
        log = logs / (name + ".log")
        start = time.monotonic()
        with log.open("wb") as stream:
            proc = subprocess.run([str(lean), *manifest["options"], "--root=" + str(src),
                                   "-o", str(out), str(path)], cwd=src, env=env,
                                  stdout=stream, stderr=subprocess.STDOUT)
        entry = {"source": base.digest(data), "imports": imports[name], "key": keys[name],
                 "returncode": proc.returncode, "seconds": round(time.monotonic() - start, 3),
                 "log": base.digest(log.read_bytes())}
        if proc.returncode == 0:
            entry["object"] = base.digest(out.read_bytes())
        return name, entry

    failure = None
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while remaining or running:
            while ready and len(running) < args.jobs and failure is None:
                _, name = heapq.heappop(ready)
                running[pool.submit(compile_one, name)] = name
                print(f"building {name} ({len(completed) + len(running)}/{len(sources)})", flush=True)
            if not running:
                if failure is not None:
                    break
                if remaining:
                    raise RuntimeError("dependency cycle or unschedulable modules")
                break
            finished, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                _, entry = future.result()
                manifest["modules"][name] = entry
                record()
                if entry["returncode"]:
                    failure = name
                    print(f"Lean FAILED on {name} after {entry['seconds']}s", flush=True)
                    log = logs / (name + ".log")
                    sys.stdout.write(log.read_text("utf8", errors="replace")[-5000:])
                    continue
                completed.add(name)
                remaining -= 1
                done += 1
                print(f"[{done}/{remaining + done}] {name} {entry['seconds']}s", flush=True)
                for child in dependents[name]:
                    if child in remaining_deps:
                        remaining_deps[child] -= 1
                        if remaining_deps[child] == 0:
                            heapq.heappush(ready, (index[child], child))
    if failure is not None:
        raise SystemExit(f"Lean failed on {failure}")

    if args.target.endswith("Audit"):
        audit = (logs / (args.target + ".log")).read_text("utf-8-sig")
        audited = {m.group(1): m.group(2)
                   for m in re.finditer(r"(?m)^MODULE ([^ ]+) (\d+)", audit)}
        if set(audited) != set(sources) - {args.target}:
            raise RuntimeError(f"module mismatch {set(audited) ^ (set(sources) - {args.target})}")
        expected = f"VERIFIED {len(audited)} modules and {sum(map(int, audited.values()))} constants"
        if expected not in audit:
            raise RuntimeError("audit count mismatch")
        manifest["audit"] = expected
        print(expected, flush=True)
    record()
    print("Manifest SHA256", base.digest(oldfile.read_bytes()))


if __name__ == "__main__":
    main()
