#!/usr/bin/env python3
"""Compile a pinned source snapshot and check the selected theorems' actual axioms.

No theorem is accepted merely because its source lacks the word `sorry`.
The report is written on success and failure, and is never itself a proof.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text(encoding="utf-8"))
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)", re.M)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def download(url: str, target: Path, digest: str) -> None:
    if target.exists():
        if sha256(target) != digest:
            raise RuntimeError(f"Existing file has the wrong SHA-256: {target}")
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(target.name + ".partial")
    try:
        with urllib.request.urlopen(url, timeout=90) as response, temporary.open("wb") as out:
            shutil.copyfileobj(response, out)
        if sha256(temporary) != digest:
            raise RuntimeError(f"Downloaded file has the wrong SHA-256: {url}")
        temporary.replace(target)
    finally:
        temporary.unlink(missing_ok=True)


def read_imports(path: Path) -> list[str]:
    # These reviewed modules put imports on their own lines. Drop trailing line comments.
    return [name for match in IMPORT.finditer(path.read_text(encoding="utf-8"))
            for name in match.group(1).split("--", 1)[0].split()]


def command(argv: list[str], cwd: Path, env: dict[str, str], log: Path) -> str:
    log.parent.mkdir(parents=True, exist_ok=True)
    print("Running:", " ".join(argv), flush=True)
    with log.open("w", encoding="utf-8") as stream:
        proc = subprocess.run(argv, cwd=cwd, env=env, stdout=stream,
                              stderr=subprocess.STDOUT, text=True)
    result = log.read_text(encoding="utf-8", errors="replace")
    if proc.returncode:
        raise RuntimeError(f"Command exited {proc.returncode}; see {log}\n{result[-10000:]}")
    return result


def git_head(path: Path, env: dict[str, str]) -> str:
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path,
                                   env=env, text=True).strip()


def ensure_oma_checkout(checkout: Path, runtime: Path, env: dict[str, str], logs: Path,
                        bootstrap: bool) -> None:
    if checkout.exists():
        return
    if not bootstrap:
        raise RuntimeError("Transitive OMA sources are missing; supply --oma-checkout or --bootstrap")
    pin = PINS["oma_reduction"]
    command(["git", "init", str(checkout)], runtime, env, logs / "oma-init.log")
    command(["git", "-C", str(checkout), "remote", "add", "origin",
             f"https://github.com/{pin['repository']}.git"], runtime, env, logs / "oma-remote.log")
    command(["git", "-C", str(checkout), "fetch", "--depth", "1", "--filter=blob:none",
             "origin", pin["commit"]], runtime, env, logs / "oma-fetch.log")


def check_environment(fc: Path, env: dict[str, str], report: dict) -> None:
    expected = PINS["formal_conjectures"]["commit"]
    actual = git_head(fc, env)
    if actual != expected:
        raise RuntimeError(f"Formal Conjectures pin mismatch: {actual} != {expected}")
    tracked_changes = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=fc, env=env, text=True)
    if tracked_changes.strip():
        raise RuntimeError("Formal Conjectures has modified tracked files; use a clean pinned checkout")
    manifest = fc / "lake-manifest.json"
    data = json.loads(manifest.read_text(encoding="utf-8"))
    packages = {p["name"]: p for p in data["packages"]}
    if packages["mathlib"]["rev"] != PINS["mathlib_commit"]:
        raise RuntimeError("Mathlib revision in the Formal Conjectures manifest is not the pin")
    report["formal_conjectures_commit"] = actual
    report["lake_manifest_sha256"] = sha256(manifest)
    report["dependency_pins"] = {name: p.get("rev") for name, p in sorted(packages.items())}


def closure(targets: list[str], sources: dict[str, Path]) -> list[str]:
    ordered: list[str] = []
    active: set[str] = set()
    done: set[str] = set()

    def visit(name: str) -> None:
        if name in done:
            return
        if name in active:
            raise RuntimeError(f"Local import cycle at {name}")
        if name not in sources:
            raise RuntimeError(f"Missing local source module: {name}")
        active.add(name)
        for dependency in read_imports(sources[name]):
            if dependency.startswith(("Mathlib", "FormalConjectures", "Lean", "Std", "Batteries")):
                continue
            visit(dependency)
        active.remove(name)
        done.add(name)
        ordered.append(name)

    for target in targets:
        visit(target)
    return ordered


def fetch_oma_imports(targets: list[str], sources: dict[str, Path], checkout: Path,
                      runtime: Path, env: dict[str, str], logs: Path, bootstrap: bool) -> None:
    """Resolve only needed OMA modules from immutable git objects, preserving source bytes."""
    pin = PINS["oma_reduction"]
    seen: set[str] = set()
    mapping: dict[str, str] | None = None

    def prepare() -> dict[str, str]:
        ensure_oma_checkout(checkout, runtime, env, logs, bootstrap)
        paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", pin["commit"],
                                         "reductions"], cwd=checkout, env=env, text=True).splitlines()
        result = {}
        for path in paths:
            if path.endswith(".lean"):
                module = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9_]", "_", Path(path).stem)
                if module in result:
                    raise RuntimeError(f"Ambiguous OMA source-module mapping: {module}")
                result[module] = path
        return result

    def visit(module: str) -> None:
        nonlocal mapping
        if module in seen:
            return
        seen.add(module)
        if module not in sources and module.startswith("OMAReductions."):
            if mapping is None:
                mapping = prepare()
            if module not in mapping:
                raise RuntimeError(f"No source at the pinned OMA commit for {module}")
            path = runtime / "oma-sources" / (module + ".lean")
            path.parent.mkdir(exist_ok=True)
            content = subprocess.check_output(["git", "show", pin["commit"] + ":" + mapping[module]],
                                              cwd=checkout, env=env)
            path.write_bytes(content)
            sources[module] = path
        if module not in sources:
            return
        for dependency in read_imports(sources[module]):
            visit(dependency)

    for target in targets:
        visit(target)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent.parent)
    parser.add_argument("--work-dir", type=Path, default=Path(".certification-work"))
    parser.add_argument("--environment", type=Path, help="Clean pinned Formal Conjectures checkout")
    parser.add_argument("--lean-bin", type=Path, help="Directory containing the Lean 4.33.1 lean/lake executables")
    parser.add_argument("--oma-source", type=Path, help="Already downloaded exact upstream reduction")
    parser.add_argument("--oma-checkout", type=Path, help="Git checkout containing the pinned OMA commit")
    parser.add_argument("--extra-source", type=Path, action="append", default=[])
    parser.add_argument("--target", action="append", help="Module to build, repeatable; defaults are in pins.json")
    parser.add_argument("--audit", action="append", default=[], help="Additional fully qualified declaration to audit")
    parser.add_argument("--bootstrap", action="store_true", help="Download pinned runtime and missing dependencies")
    parser.add_argument("--skip-cache", action="store_true", help="Use an already downloaded dependency cache")
    parser.add_argument("--reuse-work-dir", type=Path, action="append", default=[],
                        help="Reuse objects only from a matching PASSED report with recorded object hashes")
    args = parser.parse_args()
    repo = args.repo.resolve()
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    logs = work / "logs"
    logs.mkdir(exist_ok=True)
    start = time.monotonic()
    report = {"schema_version": 1, "status": "running",
              "started_at": dt.datetime.now(dt.timezone.utc).isoformat(),
              "pins_sha256": sha256(HERE / "pins.json"),
              "harness_sha256": sha256(Path(__file__)),
              "source_repository": str(repo), "compiled_modules": [], "reused_modules": {}, "axioms": {}}
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    try:
        runtime = work / "runtime"
        runtime.mkdir(exist_ok=True)
        lean_bin = args.lean_bin.resolve() if args.lean_bin else None
        if lean_bin is None and not shutil.which("lean"):
            if not args.bootstrap:
                raise RuntimeError("Lean is unavailable. Supply --lean-bin or use --bootstrap on Linux x86_64")
            if platform.system() != "Linux" or platform.machine() not in ("x86_64", "AMD64"):
                raise RuntimeError("Automatic runtime bootstrap supports Linux x86_64; supply --lean-bin on this platform")
            asset = PINS["lean_linux_x86_64"]
            archive = runtime / "lean-4.33.1-linux.tar.zst"
            download(asset["url"], archive, asset["sha256"])
            lean_bin = runtime / "lean-4.33.1-linux" / "bin"
            if not lean_bin.exists():
                command(["tar", "--zstd", "-xf", str(archive), "-C", str(runtime)],
                        work, env, logs / "extract-toolchain.log")
            report["lean_archive_sha256"] = sha256(archive)
        if lean_bin:
            env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
        version = command(["lean", "--version"], work, env, logs / "lean-version.log").strip()
        if not re.search(r"\bversion " + re.escape(PINS["lean_version"]) + r"(?:,|\))", version):
            raise RuntimeError(f"Unexpected Lean toolchain: {version}")
        if PINS["lean_commit"] not in version:
            raise RuntimeError(f"Unexpected Lean source commit in version output: {version}")
        report["lean_version"] = version
        fc = args.environment.resolve() if args.environment else runtime / "formal-conjectures"
        if not fc.exists():
            if not args.bootstrap:
                raise RuntimeError("Pinned Formal Conjectures checkout is missing; supply --environment or --bootstrap")
            pin = PINS["formal_conjectures"]
            command(["git", "init", str(fc)], work, env, logs / "fc-init.log")
            command(["git", "-C", str(fc), "remote", "add", "origin", pin["url"]],
                    work, env, logs / "fc-remote.log")
            command(["git", "-C", str(fc), "fetch", "--depth", "1", "origin", pin["commit"]],
                    work, env, logs / "fc-fetch.log")
            command(["git", "-C", str(fc), "checkout", "--detach", pin["commit"]],
                    work, env, logs / "fc-checkout.log")
        check_environment(fc, env, report)
        if not args.skip_cache:
            command(["lake", "exe", "cache", "get"], fc, env, logs / "mathlib-cache.log")
        for name, expected in report["dependency_pins"].items():
            package = fc / ".lake" / "packages" / name
            actual = git_head(package, env)
            if actual != expected:
                raise RuntimeError(f"Dependency {name} pin mismatch: {actual} != {expected}")
            changes = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                              cwd=package, env=env, text=True)
            if changes.strip():
                raise RuntimeError(f"Dependency {name} has modified tracked files")
        if sha256(fc / "lake-manifest.json") != report["lake_manifest_sha256"]:
            raise RuntimeError("Lake changed its manifest during cache preparation")
        pin = PINS["oma_reduction"]
        oma_checkout = args.oma_checkout.resolve() if args.oma_checkout else runtime / "oma-upstream"
        upstream = args.oma_source.resolve() if args.oma_source else runtime / "PinnedReduction67422.lean"
        if not upstream.exists():
            if not args.bootstrap:
                raise RuntimeError("Upstream reduction is missing; supply --oma-source or --bootstrap")
            try:
                download(pin["url"], upstream, pin["sha256"])
            except urllib.error.URLError:
                # GitHub's raw endpoint can be throttled independently of its Git transport.
                # The fallback reads the same commit/path and still must pass the same SHA-256.
                ensure_oma_checkout(oma_checkout, runtime, env, logs, args.bootstrap)
                content = subprocess.check_output(["git", "show", pin["commit"] + ":" + pin["path"]],
                                                  cwd=oma_checkout, env=env)
                upstream.write_bytes(content)
        if sha256(upstream) != pin["sha256"]:
            raise RuntimeError("Upstream OMA reduction does not match the exact recorded SHA-256")
        sources = {p.stem: p for p in sorted(repo.glob("*.lean"))}
        for extra in args.extra_source:
            if not extra.is_file():
                raise RuntimeError(f"Extra source does not exist: {extra}")
            sources[extra.stem] = extra.resolve()
        sources[pin["module"]] = upstream
        targets = args.target or PINS["default_targets"]
        fetch_oma_imports(targets, sources, oma_checkout, runtime, env, logs, args.bootstrap)
        order = closure(targets, sources)
        report["targets"] = targets
        report["upstream_oma_commit"] = pin["commit"]
        report["upstream_oma_reduction_sha256"] = pin["sha256"]
        source_root = Path(tempfile.mkdtemp(prefix="sources-", dir=work))
        output_root = Path(tempfile.mkdtemp(prefix="objects-", dir=work))
        report["source_dir"] = str(source_root)
        report["object_dir"] = str(output_root)
        snapshots = {}
        # Freeze all inputs before a potentially long dependency build. A concurrent edit to a
        # development source cannot silently change the bytes attributed to this run.
        for name in order:
            relative = Path(*name.split(".")).with_suffix(".lean")
            snapshot = source_root / relative
            snapshot.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[name], snapshot)
            snapshots[name] = snapshot
        report["source_sha256"] = {name: sha256(snapshots[name]) for name in order}
        if closure(targets, snapshots) != order:
            raise RuntimeError("The import graph changed during source capture; rerun with stable inputs")
        reusable = []
        for prior_dir in args.reuse_work_dir:
            prior_report = prior_dir.resolve() / "report.json"
            prior = json.loads(prior_report.read_text(encoding="utf-8"))
            if prior.get("status") != "passed":
                raise RuntimeError(f"Cannot reuse objects from a non-passing report: {prior_report}")
            for key in ("lean_version", "formal_conjectures_commit", "lake_manifest_sha256", "dependency_pins"):
                if prior.get(key) != report.get(key):
                    raise RuntimeError(f"Cannot reuse {prior_report}: {key} differs")
            if not prior.get("output_sha256") or not prior.get("object_dir"):
                raise RuntimeError(f"Prior report has no checked object hashes: {prior_report}")
            reusable.append((prior_report, prior))
        report["reuse_report_sha256"] = {str(path): sha256(path) for path, _ in reusable}
        # Build the exact upstream Formal Conjectures imports, never the entire statement repository.
        external = sorted({name for module in order for name in read_imports(snapshots[module])
                           if name.startswith("FormalConjectures")})
        for name in external:
            command(["lake", "build", name + ":olean"], fc, env,
                    logs / ("dependency-" + name + ".log"))
        # Prepend only this run's freshly generated objects; Lake supplies the pinned package paths.
        env["LEAN_PATH"] = str(output_root)
        for name in order:
            relative = Path(*name.split(".")).with_suffix(".lean")
            snapshot = snapshots[name]
            output = (output_root / relative).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            reused = False
            for previous_path, previous in reusable:
                needed = closure([name], snapshots)
                if any(previous["source_sha256"].get(item) != report["source_sha256"][item]
                       for item in needed):
                    continue
                old_object = (Path(previous["object_dir"]) / relative).with_suffix(".olean")
                expected = previous["output_sha256"].get(name)
                if not expected or not old_object.is_file() or sha256(old_object) != expected:
                    raise RuntimeError(f"Previously checked object is missing or changed: {old_object}")
                shutil.copyfile(old_object, output)
                report["reused_modules"][name] = str(previous_path)
                print(f"Reusing checked object: {name}", flush=True)
                reused = True
                break
            if reused:
                continue
            command(["lake", "env", "lean", f"--root={source_root}", "-o", str(output), str(snapshot)],
                    fc, env, logs / (name + ".log"))
            report["compiled_modules"].append(name)
        report["output_sha256"] = {
            name: sha256((output_root / Path(*name.split("."))).with_suffix(".olean")) for name in order
        }
        declarations = list(dict.fromkeys([
            declaration for target in targets for declaration in PINS["audit_declarations"].get(target, [])
        ] + args.audit))
        if not declarations:
            raise RuntimeError("No axiom audit declarations selected; specify --audit")
        audit = source_root / "CertificationAudit.lean"
        audit.write_text("\n".join([f"import {name}" for name in targets] +
                                   ["", "/-! Full statement and axiom audit for the selected certification declarations. -/", ""] +
                                   [line for name in declarations for line in
                                    [f"#check {name}", f"#print axioms {name}"]]) + "\n",
                         encoding="utf-8")
        text = command(["lake", "env", "lean", f"--root={source_root}", str(audit)],
                       fc, env, logs / "axiom-audit.log")
        found = {}
        for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
            found[name] = [a.strip() for a in values.split(",") if a.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
            found[name] = []
        for name in declarations:
            if name not in found:
                raise RuntimeError(f"No axiom output found for {name}; inspect axiom-audit.log")
            report["axioms"][name] = found[name]
            extra = set(found[name]) - set(PINS["allowed_axioms"])
            if extra:
                raise RuntimeError(f"Unexpected axioms for {name}: {sorted(extra)}")
        report["status"] = "passed"
        report["interpretation"] = ("Selected declarations compiled and use only the listed axioms. "
            "Explicit theorem hypotheses remain assumptions; this is not an unconditional proof of Erdős 151.")
        return_code = 0
    except Exception as error:
        report["status"] = "failed"
        report["error"] = str(error)
        print(str(error), file=sys.stderr)
        return_code = 1
    finally:
        report["finished_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
        report["elapsed_seconds"] = round(time.monotonic() - start, 3)
        report["log_sha256"] = {p.name: sha256(p) for p in sorted(logs.glob("*.log"))}
        destination = work / "report.json"
        destination.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Certification status: {report['status']}; report: {destination}", flush=True)
    return return_code


if __name__ == "__main__":
    raise SystemExit(main())
