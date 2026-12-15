"""Rebuild the rank-free proof from a Git tree without project object caches.

Run from the workspace root. The external inputs are the installed Lean
toolchain, the formal-conjectures library with its Lake dependencies, and the
generated OMAReductions source tree. The log lists source and output hashes.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
OMA = ROOT / "open-math-agents" / ".oma"
IMPORT = re.compile(r"(?m)^(?:public )?import\s+([\w.«»]+)")
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "FormalConjectures"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, root=ROOT):
    return subprocess.check_output(["git", *args], cwd=root)


def snapshot(rev, formal, target):
    """Read sources from a single revision, in dependency order."""
    sources, imports, stack = {}, {}, set()
    batch = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        def visit(module):
            if module in sources:
                return
            if module in stack:
                raise RuntimeError(f"cycle at {module}")
            if not re.fullmatch(r"[\w.]+", module):
                raise ValueError(module)
            stack.add(module)
            path = Path(*module.split(".")).with_suffix(".lean")
            if module.startswith("OMAReductions."):
                data = (formal / path).read_bytes()
            else:
                batch.stdin.write(f"{rev}:{path.as_posix()}\n".encode())
                batch.stdin.flush()
                header = batch.stdout.readline().split()
                if len(header) != 3 or header[1] != b"blob":
                    raise RuntimeError(f"missing {path} at {rev}")
                data = batch.stdout.read(int(header[-1]))
                if batch.stdout.read(1) != b"\n":
                    raise RuntimeError(f"short read at {path}")
            deps = [d for d in IMPORT.findall(data.decode("utf-8-sig"))
                    if d.split(".")[0] not in EXTERNAL]
            # Work through small numerical modules before the graph imports.
            for dep in sorted(deps, key=lambda d: ("OMAReductions" in d, d)):
                visit(dep)
            stack.remove(module)
            imports[module] = deps
            sources[module] = (path, data)
        visit(target)
    finally:
        batch.stdin.close()
        batch.wait()
    return sources, imports


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--revision", default="HEAD")
    ap.add_argument("--lean", type=Path, default=OMA / "toolchain" / "bin" /
                    ("lean.exe" if os.name == "nt" else "lean"))
    ap.add_argument("--formal", type=Path, default=OMA / "formal-conjectures")
    ap.add_argument("--reductions", type=Path,
                    help="Directory containing OMAReductions/ from the verification archive")
    ap.add_argument("--out", type=Path)
    ap.add_argument("--target", default="Order67G11Audit")
    ap.add_argument("--plan", action="store_true", help="List the frozen import graph only")
    ap.add_argument("--resume", action="store_true",
                    help="Reuse successful steps only if the entire input closure and output still match")
    args = ap.parse_args()
    rev = git("rev-parse", "--verify", args.revision + "^{commit}").decode().strip()
    lean, formal = args.lean.resolve(), args.formal.resolve()
    version = subprocess.check_output([lean, "--version"]).decode().strip()
    sources, imports = snapshot(rev, (args.reductions or formal).resolve(), args.target)
    print(rev, version, len(sources), "sources", flush=True)
    if args.plan:
        for name in sources:
            print(name, " ".join(imports[name]))
        return
    base = (args.out or ROOT / ".local" / ("g11-build-" + rev[:12])).resolve()
    src, obj, logs = [base / x for x in ("src", "obj", "logs")]
    if base.exists() and any(base.iterdir()) and not args.resume:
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
        "formal_revision": git("rev-parse", "HEAD", root=formal).decode().strip(),
        "official_problem_sha256": digest(official.read_bytes()),
        "mathlib_sha256": digest((lake / "packages/mathlib/.lake/build/lib/lean/Mathlib.olean").read_bytes()),
        "options": ["-j1", "-s65536"], "modules": {}
    }
    base_key = digest(json.dumps({k: v for k, v in manifest.items()
                                  if k not in ("revision", "target", "modules")}, sort_keys=True).encode())
    def record():
        temp = base / "manifest.tmp"
        # Windows readers can hold a short-lived handle across the atomic rename.
        pending = {k: v for k, v in old.items() if k in sources}
        pending.update(manifest["modules"])
        temp.write_text(json.dumps({**manifest, "modules": pending}, indent=2, ensure_ascii=False)
                        + "\n", encoding="utf8")
        for attempt in range(60):
            try:
                temp.replace(base / "manifest.json")
                break
            except PermissionError:
                if attempt == 59:
                    raise
                time.sleep(0.25)
    oldfile = base / "manifest.json"
    old = json.loads(oldfile.read_bytes())["modules"] if args.resume and oldfile.exists() else {}
    for index, (name, (rel, data)) in enumerate(sources.items(), 1):
        path = src / rel
        out = (obj / rel).with_suffix(".olean")
        path.parent.mkdir(parents=True, exist_ok=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        log = logs / (name + ".log")
        key = digest((base_key + name + digest(data) + "".join(
            manifest["modules"][d]["key"] for d in imports[name])).encode())
        entry = old.get(name, {})
        if (entry.get("key") == key and entry.get("returncode") == 0
                and out.is_file() and digest(out.read_bytes()) == entry.get("object")
                and log.is_file() and digest(log.read_bytes()) == entry.get("log")):
            manifest["modules"][name] = entry
            print(f"{index}/{len(sources)} verified earlier build of {name}", flush=True)
            continue
        print(f"{index}/{len(sources)} building {name}", flush=True)
        start = time.monotonic()
        with log.open("wb") as stream:
            proc = subprocess.run([lean, *manifest["options"], "--root=" + str(src), "-o", out, path],
                                  cwd=src, env=env, stdout=stream, stderr=subprocess.STDOUT)
        m = {"source": digest(data), "imports": imports[name], "key": key,
             "returncode": proc.returncode, "seconds": round(time.monotonic()-start, 3),
             "log": digest(log.read_bytes())}
        manifest["modules"][name] = m
        if proc.returncode:
            record()
            sys.stdout.buffer.write(log.read_bytes()[-5000:])
            raise SystemExit(f"Lean failed on {name}")
        m["object"] = digest(out.read_bytes())
        record()
    if args.target.endswith("Audit"):
        audit = (logs / (args.target + ".log")).read_text("utf-8-sig")
        audited = dict(re.findall(r"(?m)^MODULE ([^ ]+) (\d+)", audit))
        if set(audited) != set(sources) - {args.target}:
            raise RuntimeError(f"module mismatch {set(audited) ^ (set(sources) - {args.target})}")
        expected = f"VERIFIED {len(audited)} modules and {sum(map(int, audited.values()))} constants"
        if expected not in audit:
            raise RuntimeError("audit count mismatch")
        manifest["audit"] = expected
        print(expected)
    record()
    print("Manifest SHA256", digest(oldfile.read_bytes()))


if __name__ == "__main__":
    main()
