# Reproduction and provenance

The source ref [research/rr-36-synthesis](https://github.com/Drefetr/open-math-agents/tree/research/rr-36-synthesis) on Drefetr/open-math-agents resolved to the requested **382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b** at refresh and again before publication. There are no changes from the reference. The assigned ref research/rr-46-referee was absent at initial inspection. The base Parallel tree contained just 12-, 24- and 36-synthesis.

Direct Git transport failed. I used the GitHub connector to materialize an isolated sparse checkout with the original base commit and tree objects along the relevant paths, validating object hashes. The root tree was `63cb0904f73ff6de3d09b8f5fe669e6bbad22c2e`. All pinned earlier reports and dependencies used here were in a separate temporary overlay. No source under review was changed. The only deliverable directory is `RamseyRelative/Parallel/46-referee/`.

| Inputs relative to RamseyRelative/Parallel | Commit | Material in the replay |
|---|---|---|
| 19-spoke | 2564b22e1ba4a211bc38826645fd543697115336 | All four files |
| 20-batch | ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb | check.py and cover.py required by 32 |
| 31-exchange | dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500 | All ten files including the switch certificate |
| 32-triple | 8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088 | All eleven files |
| 33-search | f6ef49aef8c2686b0facf1094caf7ea4e99ef036 | verify.py and host.py required by 36 local |

[replay.py](replay.py) checks all 29 blobs against the ledgers of 24 and 36 before running their controls. It also checks the local transcript of 36 and the matching-merge portion of Traces/Checks.txt. We did not need a full all-round overlay or a Lean build.

## Commands

Run at the repository root with the pinned Git objects available. The following exports just the relevant directories to a fresh temporary location. For a full staged overlay the source [stage.py](../36-synthesis/stage.py) is also compatible.

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0
d=RamseyRelative/Parallel/46-referee
tmp=$(mktemp -d)
p="$tmp/RamseyRelative/Parallel"
while read -r name sha; do
    git archive "$sha" -- "RamseyRelative/Parallel/$name" | tar -x -C "$tmp"
done <<'PINS'
19-spoke 2564b22e1ba4a211bc38826645fd543697115336
20-batch ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb
31-exchange dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500
32-triple 8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088
33-search f6ef49aef8c2686b0facf1094caf7ea4e99ef036
PINS
python3 -B "$d/replay.py" "$p" > "$tmp/replay"
diff -u "$d/Checks.txt" "$tmp/replay"
(ulimit -t 120; ulimit -v 1048576; timeout 180s python3 -B "$d/make_boundary.py") > "$tmp/boundary.json"
cmp "$d/boundary.json" "$tmp/boundary.json"
```

Linux, Python 3.12.16 standard library, assertions enabled. The wrapper runs sequentially with limits of 120 CPU seconds, 180 wall seconds and 1 GiB address space **per child**. The boundary generator runs separately under the displayed limits. The replay took about 28 seconds here, regeneration about one second. [Checks.txt](Checks.txt) records the deterministic output. A timeout, failed assertion, missing blob or difference is a failed replay, never a proof of infeasibility.

## What was verified

* 19 checks finite colourable examples, including two kinds of leg obstruction. 31 checks the link and selector controls and regenerates both witness files to stdout. The independent pinned checker verifies every switch row. 32 checks the block certificate, actual finite rows, availability and debt controls, the unforced two-layer model and projection cases. 36 checks its original local counts. The Live replay includes 1,326 small matching merges and the balanced identity through 4,096 layers. None of these finite graphs stands in for the existential sender host.
* [audit.py](audit.py) imports neither earlier checkers nor the boundary generator. It tests all 1,024 edge words on the two pentagons. It reconstructs the circulant by distances, testing all 8,192 subsets, the exact 599-row domain and all witnesses and zero entries of SwitchProof.json. It checks the common insertion row on the link and the cyclic charge for every source subset and every assignment of three loss cases through seven copies. The latter verifies the counting step alone.
* [boundary.json](boundary.json) indexes old graphs by integer masks of the lexicographically ordered pairs of 0 through 6, least significant bit first. Positive entries are three row masks followed by the internal mask in pair order 01, 02, 12. The verifier checks every triangle and five-set on the resulting ten labels. It expands all representative permutations and separately counts the full domain from all $2^{21}$ masks by triangle and five-set tests. Distinct orbits covering the exact count certify completeness. For each of the two null entries it independently takes all old independent sets, filters rows only by independence and the mandatory top test, and checks all 680 multisets of three remaining rows with all seven triangle-free internal graphs. A shared contact on an internal edge or an independent selection violating the cap certifies each failure. This exhaustive replay does not trust the search's ordering, pruning or negative answers. [make_boundary.py](make_boundary.py) is optional regeneration.
* For the four-corner test the private graphs are a single edge with two isolates at $(b,k)=(4,3)$ and a pentagon at $(5,2)$. Each has two separate copies, all auxiliary targets, one neutral target and one free label. Every possible map to a containing private maximum is used independently in each copy. The default is the first maximum in subset order. The verifier maximizes the one-class count over all private independent sets and nonempty class projections, allowing every compatible target and free or extra vertex by their exact contributions. Both-class and empty projections have separate bounds. Predecessor closure is compared only after computing this maximum. The checks include failure sets meeting the default. These small tests address the rank lemma without any sender or liveness claim.

## Verification boundary

The audit, selector proofs, sender existence, adaptive conclusions, insertion theorem, predecessor criterion, unrestricted comparison and small-order strengthening are mathematical arguments. The switch lemma of 31 Two also has its finite exhaustive certificate. [Inputs](Inputs.md) identifies the external finite-line statement and proves a sufficient version directly. [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean), [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean) and [Intrinsic20](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean) are existing Lean sources inspected for the rule, predicates and applicable witness floors. There is **no new kernel check**, no solver assumption and no claim of having run a Lean build of the constructions.
