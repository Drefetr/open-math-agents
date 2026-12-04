"""Split one order-sixteen width witness by its first selected mask."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from emit_sixteen_certificates import automorphisms, pack, sparse_cover, width_options, witness_parts


HERE = Path(__file__).resolve().parent


def emit(args):
    levels = json.loads(args.atlas.read_bytes())["levels"]
    outside = levels[8][args.outside]
    neighbors = levels[7][args.neighbors]
    profiles = [entry for entry in json.loads((HERE / "sparse_cuts.json").read_bytes())
                if entry["outside"] == args.outside and entry["neighbors"] == args.neighbors]
    selected = sparse_cover(profiles, automorphisms(neighbors))
    witness = selected[args.witness_index]
    widths, rows, triples = witness_parts(witness)
    row = witness["selected_rows"][0]
    first_options = width_options(outside, witness["widths"][row])

    stem = f"Order67ResidualSixteenS{args.outside}N{args.neighbors}CachedCheck{args.witness_index}"
    common, touching = pack(outside)
    problem = f"8 7 #{neighbors} {common} {touching} residualRootWidthOptions{args.outside}"
    header = (
        "/-! Kernel checks for a finite first-row mask partition. -/\n"
        "namespace Erdos151.Order67\n"
        "set_option maxHeartbeats 0\n"
        "set_option maxRecDepth 100000\n\n"
    )
    imports = "import Order67ResidualRootTripleWidths\nimport Order67ResidualRootPackedWidthOptions\n"
    witness_term = f"({widths}, {rows}, {triples})"
    buckets = [first_options[i:i + args.chunk_size]
               for i in range(0, len(first_options), args.chunk_size)] or [[]]
    args.output.mkdir(parents=True, exist_ok=True)
    names = []
    for bucket in buckets:
        key = sha256(bytes(bucket)).hexdigest()[:16]
        name = f"{stem}Bucket{key}"
        names.append(name)
        contents = imports + "\n" + header + f"""theorem {name} :
    residualRootTripleWidthBucketCheck {problem} {witness_term} {bucket} = true := by
  decide +kernel

end Erdos151.Order67
"""
        (args.output / f"{name}.lean").write_text(contents, encoding="utf-8", newline="\n")
    cases = " | ".join("rfl" for _ in buckets)
    proofs = "\n".join(f"    · exact {name}" for name in names)
    contents = imports + "".join(f"import {name}\n" for name in names) + "\n" + header
    contents += f"""theorem {stem} :
    residualRootTripleWidthWitnessCheckWithOptions {problem} [{witness_term}] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := {buckets})
  · decide
  · decide +kernel
  · intro bucket hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with {cases}
{proofs}

end Erdos151.Order67
"""
    (args.output / f"{stem}.lean").write_text(contents, encoding="utf-8", newline="\n")
    print(f"{stem}: first row {row}, {len(first_options)} masks, {len(buckets)} buckets emitted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", required=True, type=Path)
    parser.add_argument("--outside", required=True, type=int)
    parser.add_argument("--neighbors", required=True, type=int)
    parser.add_argument("--witness-index", required=True, type=int)
    parser.add_argument("--chunk-size", type=int, default=5)
    parser.add_argument("--output", type=Path, default=HERE / "generated-buckets")
    args = parser.parse_args()
    if args.chunk_size <= 0 or args.witness_index < 0:
        parser.error("chunk size must be positive and witness index nonnegative")
    emit(args)


if __name__ == "__main__":
    main()
