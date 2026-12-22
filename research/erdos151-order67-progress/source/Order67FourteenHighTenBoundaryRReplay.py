"""Run and assert the seven- and eight-boundary-R replay scopes."""

import argparse
import ast
from dataclasses import dataclass
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess


@dataclass(frozen=True)
class Scope:
    name: str
    options: str
    skeletons: int
    cuts: int
    labels: int
    marked: int = 0
    survivors: int = 0


SEVEN = (
    Scope("matching-0", "--singletons=0 --degree-two=0 --edges=0 --local-isolate-cut", 1, 386, 133, 7),
    Scope("matching-1", "--singletons=0 --degree-two=0 --edges=1 --local-isolate-cut", 1, 2995, 2377, 91),
    Scope("matching-2", "--singletons=0 --degree-two=0 --edges=2 --local-isolate-cut", 1, 3482, 42976, 2157),
    Scope("matching-3", "--singletons=0 --degree-two=0 --edges=3 --local-isolate-cut", 1, 572, 36530, 2918),
    Scope("p3-four-isolates", "--singletons=0 --degree-two=1 --edges=2", 1, 21063, 20260, 3),
    Scope("i3-k2", "--singletons=0 --isolates=3 --degree-two=2", 1, 18813, 56646, 18),
    Scope("i3-k4", "--singletons=0 --isolates=3 --degree-two=4", 1, 4293, 17804),
    Scope("i3-s1", "--singletons=1 --isolates=3", 1, 20166, 0),
    Scope("i1-s6", "--singletons=6 --isolates=1", 1, 42, 0),
    Scope("i2-s0", "--singletons=0 --isolates=2", 3, 29612, 1358627, 530),
    Scope("i2-s1", "--singletons=1 --isolates=2", 2, 45772, 8),
    Scope("i2-s2", "--singletons=2 --isolates=2", 1, 1987, 4),
    Scope("i1-s0-k2", "--singletons=0 --isolates=1 --degree-two=2", 2, 12042, 658477, 156),
    Scope("i1-s0-k4", "--singletons=0 --isolates=1 --degree-two=4", 2, 9822, 949465, 154),
    Scope("i1-s0-k6", "--singletons=0 --isolates=1 --degree-two=6", 1, 903, 1182654, 846),
    Scope("i1-s1", "--singletons=1 --isolates=1", 5, 48882, 92),
    Scope("i1-s2", "--singletons=2 --isolates=1", 5, 23649, 20),
    Scope("i1-s3", "--singletons=3 --isolates=1", 1, 2269, 0),
    Scope("i1-s4", "--singletons=4 --isolates=1", 1, 413, 0),
    Scope("i0-s0", "--singletons=0 --isolates=0", 7, 9379, 4746064, 140),
    Scope("i0-s1-k1", "--singletons=1 --isolates=0 --degree-two=1", 2, 7009, 60),
    Scope("i0-s1-k3", "--singletons=1 --isolates=0 --degree-two=3", 4, 15231, 401),
    Scope("i0-s1-k5", "--singletons=1 --isolates=0 --degree-two=5", 3, 4978, 9711, 5),
    Scope("i0-s2-k1", "--singletons=2 --isolates=0 --degree-two=1", 2, 9210, 125),
    Scope("i0-s2-k3", "--singletons=2 --isolates=0 --degree-two=3", 6, 12324, 0),
    Scope("i0-s2-k5", "--singletons=2 --isolates=0 --degree-two=5", 3, 1604, 0),
    Scope("i0-s3-k1", "--singletons=3 --isolates=0 --degree-two=1", 1, 2758, 0),
    Scope("i0-s3-k3", "--singletons=3 --isolates=0 --degree-two=3", 4, 3867, 0),
    Scope("i0-s4", "--singletons=4 --isolates=0", 4, 1183, 0),
    Scope("i0-s5", "--singletons=5 --isolates=0", 1, 238, 0),
    Scope("i0-s6", "--singletons=6 --isolates=0", 1, 43, 0),
)


EIGHT = (
    Scope("matching-2", "--singletons=0 --degree-two=0 --isolates=4", 1, 380, 266, 16),
    Scope("matching-3", "--singletons=0 --degree-two=0 --isolates=2", 1, 78, 861, 114),
    Scope("matching-4", "--singletons=0 --degree-two=0 --isolates=0", 1, 8, 937, 116, 42),
    Scope("k1", "--singletons=0 --degree-two=1", 3, 5195, 1952, 10),
    Scope("k2", "--singletons=0 --degree-two=2", 5, 7737, 11361, 1),
    Scope("k3", "--singletons=0 --degree-two=3", 3, 8670, 12705),
    Scope("k4", "--singletons=0 --degree-two=4", 7, 9685, 24102),
    Scope("k5", "--singletons=0 --degree-two=5", 4, 5962, 12030),
    Scope("k6", "--singletons=0 --degree-two=6", 5, 3276, 31634, 1, 1),
    Scope("k7", "--singletons=0 --degree-two=7", 1, 457, 2290),
    Scope("k8", "--singletons=0 --degree-two=8", 2, 391, 113303, 2, 2),
    Scope("i4-s1", "--singletons=1 --isolates=4", 1, 6623, 0),
    Scope("i3-s1", "--singletons=1 --isolates=3", 2, 24202, 0),
    Scope("i3-s2", "--singletons=2 --isolates=3", 1, 2696, 0),
    Scope("i2-s1", "--singletons=1 --isolates=2", 5, 40405, 0),
    Scope("i2-s2", "--singletons=2 --isolates=2", 5, 34892, 0),
    Scope("i2-s3", "--singletons=3 --isolates=2", 1, 5703, 0),
    Scope("i2-s4", "--singletons=4 --isolates=2", 1, 1445, 0),
    Scope("i2-s6", "--singletons=6 --isolates=2", 1, 165, 0),
    Scope("i1-s1", "--singletons=1 --isolates=1", 9, 50509, 25),
    Scope("i1-s2", "--singletons=2 --isolates=1", 11, 76147, 0),
    Scope("i1-s3", "--singletons=3 --isolates=1", 5, 35271, 0),
    Scope("i1-s4", "--singletons=4 --isolates=1", 4, 8697, 0),
    Scope("i1-s5", "--singletons=5 --isolates=1", 1, 2002, 0),
    Scope("i1-s6", "--singletons=6 --isolates=1", 1, 417, 0),
    Scope("i0-s1", "--singletons=1 --isolates=0", 17, 32751, 122),
    Scope("i0-s2", "--singletons=2 --isolates=0", 30, 72116, 273),
    Scope("i0-s3", "--singletons=3 --isolates=0", 20, 61391, 0),
    Scope("i0-s4", "--singletons=4 --isolates=0", 20, 27600, 0),
    Scope("i0-s5", "--singletons=5 --isolates=0", 7, 7545, 0),
    Scope("s6-sparse", "--singletons=6 --isolates=0 --max-outside-pairs=10", 7, 411, 0),
    Scope("s6-12", "--singletons=6 --isolates=0 --degree-two=0 --min-outside-pairs=12 --max-outside-pairs=12", 2, 32, 0),
    Scope("s6-13", "--singletons=6 --isolates=0 --degree-two=2 --min-outside-pairs=13 --max-outside-pairs=13", 5, 1420, 0),
    Scope("s6-14", "--singletons=6 --isolates=0 --degree-two=2 --min-outside-pairs=14", 5, 156, 0),
    Scope("s7", "--singletons=7 --isolates=0", 1, 182, 0),
    Scope("s8", "--singletons=8 --isolates=0", 2, 61, 0),
)


# The digests cover exact typed graph classes after the documented hand closures
# are aligned by isomorphism. Counts of individual labeled rows need not agree
# with those of engines that do not quotient the outside edge states.
WITNESS_CLASSES = {
    "matching-4": (16, "0b292c9df80b11361936d10d44141fdd651a17eae9547da20f03baa88c4aef5a"),
    "k6": (1, "5b61dcf6109faa004572f0be1344f513da7e65a6c0f9ef90fdc3769651bf7827"),
    "k8": (2, "176092f3047312faac184beac55168f4b977ab4137c824859fae17f24091cf56"),
}


TOTAL = re.compile(r"^total singletons \d+, uncolored (\d+): Count \{ (.+) \}$", re.MULTILINE)
DUMP = re.compile(r"^survivor (\[[^\]]+\]) (\[[^\]]+\]) (\[[^\]]+\]) (\[[^\]]+\])$", re.MULTILINE)


def reindex_mask(mask, new_index):
    return sum(1 << target for source, target in enumerate(new_index) if mask >> source & 1)


def canonical_witness(witness):
    support, bare, ordinary, types = witness
    if len(support) != 8 or len(set(support)) != 8:
        raise ValueError("A hand-closure witness must have eight distinct R supports")
    images = []
    for outside_index in permutations(range(6)):
        mapped_support = [reindex_mask(mask, outside_index) for mask in support]
        # With distinct supports, an outside permutation fixes the alignment of R.
        old_vertex = sorted(range(8), key=mapped_support.__getitem__)
        old_vertex.extend(8 + outside_index.index(index) for index in range(6))
        new_index = [old_vertex.index(vertex) for vertex in range(14)]
        images.append((
            tuple(reindex_mask(bare[vertex], new_index) for vertex in old_vertex),
            tuple(reindex_mask(ordinary[vertex], new_index) for vertex in old_vertex),
            tuple(tuple(types[vertex - 8]) for vertex in old_vertex[8:]),
        ))
    return min(images)


def verify_output(scope, output, show_witnesses):
    totals = TOTAL.findall(output)
    if len(totals) != 1:
        raise ValueError(f"{scope.name}: expected one complete total, got {len(totals)}")
    skeletons, payload = totals[0]
    fields = dict(re.findall(r"(\w+): (\d+)", payload))
    observed = (int(skeletons), *(int(fields[key]) for key in ("shapes", "labeled", "r_only", "survivors")))
    expected = (scope.skeletons, scope.cuts, scope.labels, scope.marked, scope.survivors)
    if observed != expected:
        raise ValueError(f"{scope.name}: observed {observed}, expected {expected}")
    dumps = DUMP.findall(output)
    if len(dumps) != scope.survivors or len(dumps) != len(re.findall(r"^survivor ", output, re.MULTILINE)):
        raise ValueError(f"{scope.name}: incomplete or malformed witness dump")
    if dumps:
        classes = sorted({canonical_witness(tuple(map(ast.literal_eval, row))) for row in dumps})
        encoded = json.dumps(classes, separators=(",", ":")).encode("ascii")
        witness_signature = (len(classes), sha256(encoded).hexdigest())
        if witness_signature != WITNESS_CLASSES[scope.name]:
            raise ValueError(f"{scope.name}: unexpected typed witness classes {witness_signature}")
        if show_witnesses:
            for graph in classes:
                print(json.dumps(graph, separators=(",", ":")))
    print(f"{scope.name}: {observed}", flush=True)


def read_log(path):
    data = path.read_bytes()
    encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
    return data.decode(encoding).replace("\r\n", "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("seven", "eight"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--module", type=Path, help="compiled WASI verifier")
    mode.add_argument("--check-log", type=Path, help="check an existing log for one scope")
    mode.add_argument("--list", action="store_true", help="list available scopes")
    parser.add_argument("--scope", action="append", help="choose a scope, repeatable")
    parser.add_argument("--runner", type=Path, default=Path("Order67FourteenHighTenOneIsolateWasi.js"))
    parser.add_argument("--log-dir", type=Path, help="retain the raw replay outputs")
    parser.add_argument("--show-witnesses", action="store_true")
    args = parser.parse_args()

    family = SEVEN if args.family == "seven" else EIGHT
    names = {scope.name for scope in family}
    if args.scope and (unknown := set(args.scope) - names):
        parser.error(f"unknown scopes: {', '.join(sorted(unknown))}")
    scopes = [scope for scope in family if not args.scope or scope.name in args.scope]
    if args.list:
        for scope in scopes:
            print(scope.name, scope.options)
        return
    if args.check_log and len(scopes) != 1:
        parser.error("--check-log requires exactly one selected scope")
    if args.log_dir:
        args.log_dir.mkdir(parents=True, exist_ok=True)
    for scope in scopes:
        if args.check_log:
            output = read_log(args.check_log)
        else:
            command = [
                "node", "--disable-warning=ExperimentalWarning", str(args.runner), str(args.module),
                *scope.options.split(), "--dump",
            ]
            print(f"Running {args.family} {scope.name}", flush=True)
            result = subprocess.run(command, check=True, capture_output=True, encoding="utf-8")
            output = result.stdout
            if args.log_dir:
                (args.log_dir / f"{args.family}-{scope.name}.log").write_text(output, encoding="utf-8")
        verify_output(scope, output, args.show_witnesses)


if __name__ == "__main__":
    main()
