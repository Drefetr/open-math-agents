"""Generate LRAT traces for the exact DIMACS files exported by Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def source_digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def generate(directory, cadical, lean):
    cases = []
    for exterior in range(8):
        for width in range(3):
            stem = f"exterior-{exterior}-width-{width}"
            formula = directory / f"{stem}.cnf"
            proof = directory / f"{stem}.lrat"
            with formula.open(encoding="ascii") as source:
                tag, fmt, variables, clauses = source.readline().split()
            if (tag, fmt) != ("p", "cnf"):
                raise ValueError(f"Invalid DIMACS header for {stem}")
            run = subprocess.run(
                [cadical, "-q", "--lrat", "--no-binary", str(formula), str(proof)],
                capture_output=True,
                text=True,
            )
            if run.returncode != 20 or not proof.is_file() or not proof.stat().st_size:
                raise RuntimeError(f"CaDiCaL failed to refute {stem}: {run.returncode}")
            cases.append({
                "exterior_index": exterior,
                "width_index": width,
                "formula": formula.name,
                "formula_sha256": digest(formula),
                "variables": int(variables),
                "clauses": int(clauses),
                "proof": proof.name,
                "proof_sha256": digest(proof),
            })
    manifest = {
        "cadical": subprocess.check_output([cadical, "--version"], text=True).strip(),
        "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
        "source_sha256_lf": {
            source: source_digest(Path(__file__).with_name(source))
            for source in (
                Path(__file__).name,
                "Order67FourFiveEighteenCertificateExport.lean",
                "Order67FourFiveEighteenCNF.lean",
                "Order67GraphProjectionCNF.lean",
                "Order67RootedCutCNF.lean",
                "Order67ResidualTwelveExactAtlasData.lean",
            )
        },
        "cases": cases,
    }
    (directory / "manifest.json").write_bytes((json.dumps(manifest, indent=2) + "\n").encode("ascii"))
    print(f"Generated {len(cases)} LRAT traces.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cadical", default="cadical")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    generate(args.directory, args.cadical, args.lean)
