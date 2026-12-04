"""Check the source hashes and replay the order-sixteen Lean certificate."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def main():
    bundle = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--build", type=Path, default=bundle / "build")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    manifest = json.loads((bundle / "manifest.json").read_bytes())
    inputs = manifest.get("regeneration_inputs", [])
    for entry in manifest["modules"] + inputs:
        source = bundle / entry["file"]
        normalized = source.read_text(encoding="utf-8").encode("utf-8")
        if hashlib.sha256(normalized).hexdigest() != entry["sha256"]:
            raise ValueError(f"Unexpected source hash for {entry['file']}")
    if args.verify_only:
        print(f"Verified {len(manifest['modules'])} Lean source hashes and {len(inputs)} regeneration inputs.")
        return
    lean = Path(args.lean)
    executable = str(lean.resolve()) if lean.exists() else args.lean
    output = args.build.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    paths = [str(output), env.get("LEAN_PATH", "")]
    env["LEAN_PATH"] = os.pathsep.join(path for path in paths if path)
    for entry in manifest["modules"]:
        module = entry["module"]
        print(f"Checking {module}", flush=True)
        subprocess.run(
            [executable, *manifest["replay_arguments"], "-o", str(output / f"{module}.olean"),
             str(bundle / entry["file"])],
            cwd=bundle, env=env, check=True,
        )


if __name__ == "__main__":
    main()
