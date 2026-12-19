#!/usr/bin/env python3
"""Validate the pinned historical verification archive and extract its reductions.

Only regular Lean source members under OMAReductions/ are written to the
external reductions directory.  No symlinks, links, device files, absolute
paths, or parent-directory components are accepted.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tarfile


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True,
                    help="Fresh external parent directory that will contain OMAReductions/")
    ap.add_argument("--expected-sha256", default="")
    ap.add_argument("--replace", action="store_true",
                    help="Replace an existing OMAReductions directory under --out")
    args = ap.parse_args()

    data = args.archive.read_bytes()
    actual = sha256_bytes(data)
    if args.expected_sha256 and actual != args.expected_sha256.lower():
        raise SystemExit(f"archive SHA-256 {actual} does not match {args.expected_sha256}")

    selected = {}
    with tarfile.open(args.archive, "r:gz") as tar:
        names = []
        evidence = None
        for member in tar.getmembers():
            name = member.name
            names.append(name)
            if name.startswith("/") or ".." in Path(name).parts:
                raise SystemExit(f"unsafe archive member path: {name}")
            if not (member.isfile() or member.isdir()):
                raise SystemExit(f"non-regular archive member: {name}")
            if name == "evidence.json":
                evidence = json.loads(tar.extractfile(member).read().decode("utf-8"))
            if re.fullmatch(r"OMAReductions/[A-Za-z0-9_]+\.lean", name):
                if not member.isfile():
                    raise SystemExit(f"OMAReductions member is not a regular file: {name}")
                payload = tar.extractfile(member).read()
                selected[name] = payload
        if len(names) != len(set(names)):
            raise SystemExit("archive has duplicate member names")
        if evidence is None or "revision" not in evidence or "hashes" not in evidence:
            raise SystemExit("archive has no usable evidence.json")
        for name, payload in selected.items():
            if evidence["hashes"].get(name) != sha256_bytes(payload):
                raise SystemExit(f"evidence.json hash mismatch for {name}")
    if len(selected) != 4:
        raise SystemExit(f"expected four OMAReductions sources, found {len(selected)}")

    target = args.out / "OMAReductions"
    if target.exists():
        existing = {p.relative_to(args.out).as_posix(): p.read_bytes()
                    for p in target.rglob("*") if p.is_file()}
        if existing != selected or any(p.is_dir() for p in target.rglob("*")):
            if not args.replace:
                raise SystemExit(f"{target} differs; pass --replace to recreate it")
            shutil.rmtree(target)
            target.mkdir(parents=True)
    else:
        target.mkdir(parents=True)

    record = {
        "archive": args.archive.name,
        "archive_sha256": actual,
        "source_revision": evidence["revision"],
        "members": {},
    }
    for name, payload in sorted(selected.items()):
        dest = args.out / name
        dest.write_bytes(payload)
        record["members"][name] = {"sha256": sha256_bytes(payload), "size": len(payload)}
    (args.out / "extraction.json").write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
