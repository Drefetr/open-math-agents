#!/usr/bin/env python3
"""Rebuild selected order-67 Lean modules and audit their theorem axioms.

The caller supplies the pinned Lean installation and an existing, clean Mathlib
checkout with its downloaded cache. No sources, packages, or toolchain versions
are changed by this command. Build output and complete logs go to a new directory.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z_][A-Za-z_0-9'.]*)\s*(?:--.*)?$")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
    return digest.hexdigest()


def captured(command: list[str], *, cwd: Path, env=None, timeout=120) -> str:
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command[0]} failed ({result.returncode}): "
                           f"{result.stderr.strip() or result.stdout.strip()}")
    return result.stdout.strip()


def git_pin(path: Path, expected: str) -> dict:
    actual = captured(["git", "rev-parse", "HEAD"], cwd=path)
    if actual != expected:
        raise RuntimeError(f"Wrong revision in {path}: {actual}; expected {expected}")
    tracked = captured(["git", "status", "--porcelain", "--untracked-files=no"], cwd=path)
    if tracked:
        raise RuntimeError(f"Tracked sources are modified in {path}:\n{tracked}")
    return {"revision": actual, "tracked_sources_clean": True}


def mathlib_pins(path: Path) -> dict:
    result = {"mathlib": git_pin(path, MATHLIB_COMMIT), "packages": {}}
    manifest = path / "lake-manifest.json"
    result["lake_manifest_sha256"] = sha256(manifest)
    data = json.loads(manifest.read_text(encoding="utf-8"))
    for package in data["packages"]:
        if package["type"] != "git":
            raise RuntimeError(f"Unexpected package source: {package['name']}")
        source = path / data["packagesDir"] / package["name"]
        result["packages"][package["name"]] = git_pin(source, package["rev"])
    return result


def local_modules(repo: Path, requested: list[str]) -> list[tuple[str, Path]]:
    """Topologically order local imports; external imports are resolved by Lake."""
    done: set[str] = set()
    active: set[str] = set()
    ordered = []

    def visit(name: str):
        if not MODULE.fullmatch(name):
            raise ValueError(f"Invalid module name: {name!r}")
        if name in done:
            return
        if name in active:
            raise ValueError(f"Local import cycle involving {name}")
        source = repo.joinpath(*name.split(".")).with_suffix(".lean")
        if not source.is_file():
            raise ValueError(f"Missing local module: {source}")
        active.add(name)
        for line in source.read_text(encoding="utf-8").splitlines():
            match = IMPORT.fullmatch(line)
            if match:
                dependency = match.group(1)
                target = repo.joinpath(*dependency.split(".")).with_suffix(".lean")
                if target.is_file():
                    visit(dependency)
        active.remove(name)
        done.add(name)
        ordered.append((name, source))

    for name in requested:
        visit(name)
    return ordered


def parse_axioms(output: str, theorems: list[str]) -> dict[str, list[str]]:
    """Require a recognizable, allowed-axiom report for every requested theorem."""
    result = {}
    for name in theorems:
        prefix = r"'" + re.escape(name) + r"'"
        empty = re.findall(prefix + r" does not depend on any axioms\b", output)
        matches = re.findall(prefix + r" depends on axioms:\s*\[([^\]]*)\]", output, re.S)
        if len(empty) + len(matches) != 1:
            raise RuntimeError(f"Expected exactly one axiom audit for {name}")
        if empty:
            axioms = []
        else:
            axioms = [item.strip() for item in matches[0].split(",") if item.strip()]
        forbidden = set(axioms) - ALLOWED_AXIOMS
        if forbidden:
            raise RuntimeError(f"Forbidden axioms in {name}: {', '.join(sorted(forbidden))}")
        result[name] = axioms
    return result


def logged(command, *, log: Path, cwd: Path, env, timeout: int) -> dict:
    start = time.monotonic()
    with log.open("w", encoding="utf-8") as stream:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=timeout)
    record = {"command": [str(x) for x in command], "exit_code": result.returncode,
              "seconds": round(time.monotonic() - start, 3), "log": log.name,
              "log_sha256": sha256(log)}
    if result.returncode:
        tail = log.read_text(encoding="utf-8", errors="replace")[-6000:]
        raise RuntimeError(f"Lean command failed; see {log}\n{tail}")
    return record


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--lean-bin", type=Path, required=True,
                        help="Pinned Lean release's bin directory")
    parser.add_argument("--mathlib", type=Path, required=True,
                        help="Clean pinned Mathlib Git checkout with dependencies/cache")
    parser.add_argument("--module", action="append", required=True)
    parser.add_argument("--theorem", action="append", required=True)
    parser.add_argument("--output", type=Path, required=True,
                        help="New or empty output directory; existing evidence is never overwritten")
    parser.add_argument("--timeout", type=int, default=600,
                        help="Seconds allowed for each compilation or audit")
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.mathlib = args.mathlib.resolve()
    args.lean_bin = args.lean_bin.resolve()
    args.output = args.output.resolve()
    for name in args.module + args.theorem:
        if not MODULE.fullmatch(name):
            parser.error(f"Invalid Lean identifier: {name!r}")
    if len(set(args.theorem)) != len(args.theorem):
        parser.error("Duplicate theorem name")
    if args.output.exists() and any(args.output.iterdir()):
        parser.error("Output directory is not empty")
    args.output.mkdir(parents=True, exist_ok=True)
    build = args.output / "build"
    build.mkdir()
    report = {"schema": "erdos151-formal-replay-v1", "status": "running",
              "scope": "Only the explicitly named theorems, with their exact printed hypotheses",
              "replay_program_sha256": sha256(Path(__file__)),
              "modules": [], "theorems": args.theorem}
    report_path = args.output / "report.json"

    def save():
        report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n",
                               encoding="utf-8")

    save()
    try:
        suffix = ".exe" if os.name == "nt" else ""
        lean = args.lean_bin / ("lean" + suffix)
        lake = args.lean_bin / ("lake" + suffix)
        env = os.environ.copy()
        env["PATH"] = str(args.lean_bin) + os.pathsep + env.get("PATH", "")
        # Do not allow pre-existing local .oleans to satisfy these imports.
        env["LEAN_PATH"] = str(build)
        version = captured([str(lean), "--version"], cwd=args.mathlib, env=env)
        if f"version {LEAN_VERSION}," not in version or f"commit {LEAN_COMMIT}," not in version:
            raise RuntimeError(f"Unexpected Lean toolchain: {version}")
        report["lean"] = {"version_output": version, "binary_sha256": sha256(lean)}
        report["pins"] = mathlib_pins(args.mathlib)
        modules = local_modules(args.repo, args.module)
        source_hashes = {name: sha256(path) for name, path in modules}
        report["source_sha256"] = source_hashes
        report["repository_head"] = captured(["git", "rev-parse", "HEAD"], cwd=args.repo)
        save()

        for name, source in modules:
            print(f"Compiling {name}", flush=True)
            target = build.joinpath(*name.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            log = args.output / (name.replace(".", "_") + ".log")
            command = [str(lake), "env", "lean", "-j1", f"--root={args.repo}",
                       "-o", str(target), str(source)]
            record = logged(command, log=log, cwd=args.mathlib, env=env, timeout=args.timeout)
            record.update({"module": name, "source_sha256": source_hashes[name],
                           "olean_sha256": sha256(target)})
            report["modules"].append(record)
            save()

        audit = args.output / "Audit.lean"
        audit.write_text("\n".join([*(f"import {name}" for name in dict.fromkeys(args.module)),
                                   *(f"#check @{name}\n#print axioms {name}" for name in args.theorem),
                                   ""]), encoding="utf-8")
        log = args.output / "axioms.log"
        report["audit"] = logged([str(lake), "env", "lean", "-j1", str(audit)], log=log,
                                  cwd=args.mathlib, env=env, timeout=args.timeout)
        report["axioms"] = parse_axioms(log.read_text(encoding="utf-8"), args.theorem)
        if source_hashes != {name: sha256(path) for name, path in modules}:
            raise RuntimeError("Local proof sources changed during compilation")
        if report["pins"] != mathlib_pins(args.mathlib):
            raise RuntimeError("Pinned dependencies changed during compilation")
        report["status"] = "passed"
        save()
        print(f"PASS: {len(modules)} modules rebuilt; {len(args.theorem)} theorem axiom audits passed.")
        print(report_path)
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        report["status"] = "failed"
        report["error"] = str(error)
        save()
        print(f"FAIL: {error}", file=sys.stderr)
        print(report_path, file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
