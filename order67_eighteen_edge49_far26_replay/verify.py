"""Check the frozen Lean source archive and optionally unpack it for replay."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile


PACKAGE = Path(__file__).resolve().parent


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def verified_sources() -> dict[str, bytes]:
    manifest = json.loads((PACKAGE / "manifest.json").read_text(encoding="utf8"))
    generator = PACKAGE.parent / manifest["generator"]
    if generator.is_file():
        source = generator.read_bytes().replace(b"\r\n", b"\n")
        if sha256(source) != manifest["generator_source_sha256"]:
            raise ValueError("The generator hash differs from the manifest")
    archive = PACKAGE / "proof-sources.tar.gz"
    if sha256(archive.read_bytes()) != manifest["archive_sha256"]:
        raise ValueError("The source archive hash differs from the manifest")

    expected = manifest["files"]
    sources = {}
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            name = member.name
            relative = PurePosixPath(name)
            if (
                not member.isfile()
                or relative.is_absolute()
                or ".." in relative.parts
                or "\\" in name
                or ":" in name
                or name not in expected
                or name in sources
            ):
                raise ValueError(f"Unexpected archive entry {name}")
            data = tar.extractfile(member).read()
            if sha256(data) != expected[name]:
                raise ValueError(f"Source hash mismatch for {name}")
            sources[name] = data
    if set(sources) != set(expected):
        raise ValueError("The archive is missing one or more source files")

    cases = json.loads(sources["cases/selected-rows.json"])
    keys = {(case["far"], case["near"], tuple(case["widths"])) for case in cases}
    if len(cases) != manifest["cases"] or len(keys) != len(cases):
        raise ValueError("The case manifest has a missing or duplicate projection")

    for number, group in enumerate(manifest["groups"]):
        directory = f"group{number:02d}"
        if group["directory"] != directory:
            raise ValueError(f"Incorrect group order at {directory}")
        module_list = sources[f"{directory}/manifest.json"]
        modules = json.loads(module_list)
        digest = hashlib.sha256(module_list)
        for module in modules:
            digest.update(module.encode("utf8"))
            digest.update(sources[f"{directory}/{module}.lean"])
        if len(modules) != group["modules"] or digest.hexdigest() != group["source_sha256"]:
            raise ValueError(f"Build fingerprint mismatch for {directory}")
    if len(manifest["groups"]) != 8:
        raise ValueError("The replay requires eight exterior groups")
    return sources


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extract", type=Path, metavar="NEW_DIRECTORY")
    args = parser.parse_args()
    sources = verified_sources()
    if args.extract is not None:
        args.extract.mkdir(parents=True, exist_ok=False)
        for name, data in sources.items():
            destination = args.extract.joinpath(*PurePosixPath(name).parts)
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
    print(f"Verified {len(sources)} files in eight exterior groups")


if __name__ == "__main__":
    main()
