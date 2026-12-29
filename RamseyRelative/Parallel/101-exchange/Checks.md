# Verification and provenance

## Inputs

The isolated sparse checkout is based on `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The initial refresh and pre-publication refresh of `research/rr-94-synthesis` both returned that commit. No source movement was observed. The target branch and directory were absent at the initial check. Git HTTPS failed certificate validation. The GitHub connector supplied the pinned files and the Git objects for the sparse path. The base commit and ancestor trees along the path were reconstructed locally and their Git object IDs verified.

The paths below are under `RamseyRelative/Parallel/`. Other histories were read directly, without a merge or a staging overlay.

| Folder | Commit | Reading |
|---|---|---|
| 94-synthesis | `87c8681278f2e15bf684953322c1deff75651eba` | README.md, Checks.md, Bridge.md §§4 and 7 |
| 37-descent | `79be93ee8aaaa694c942c6a3cce9547424869259` | README.md, Obstruction.md |
| 79-tips | `eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10` | README.md §1, Examples.md |
| 80-completion | `0fe67d50affbef0b5b46cffd2d7aa4abad9cd77a` | README.md, Exchanges.md, Slots80.lean |

## Reproduction

From the repository root with Python 3.12 and Lean 4.33.1 on PATH, use a fresh temporary directory for compilation.

~~~bash
set -eu
p=RamseyRelative/Parallel/101-exchange
python3 -B "$p/check.py"
python3 -B "$p/example.py"
work=$(mktemp -d)
cp "$p/Exchange101.lean" "$work/"
(
  cd "$work"
  lean --version
  lean -DwarningAsError=true -o Exchange101.olean Exchange101.lean
  LEAN_PATH=. leanchecker -v Exchange101
  LEAN_PATH=. leanchecker --fresh -v Exchange101
)
~~~

## Finite controls

The proofs are on paper. The scripts test them without solver calls or input files. Assertions are required.

* [check.py](check.py) enumerates all labelled triangle-free graphs of orders zero through six. It enumerates maxima and independent insertions, groups maxima by omitted matching slots, checks the two-point lemma, and tests the balanced biclique characterization where matching equality holds. It reconstructs every switched output and checks exact support and absence of collisions. The output count for extra switches is beyond those from subsets of the single-neighbour points.
* On all labelled six-vertex $K_4$-free graphs the same script independently recomputes the bare edges and triangles after every marked erasure. It compares with the full raw filter and tests (2), (3) and exterior contact necessity. The count of genuine witnesses here is **zero**. The supported rows and available pools in this control concern raw sets. The last test compares separator reachability with all retained state assignments after deletions on bipartite graphs of order four.
* [example.py](example.py) checks the first two-cycle example by two separate encodings. One uses explicit forbidden pairs and triples, the other hand-specified neighbourhoods and internal and external common-neighbour tests. Both derive the complete family. It also checks the four simultaneous single-clone insertions on 252 vertices. For the modification with eight witnesses the script checks all core choices capable of reaching the threshold, using both forbidden constraints and direct adjacency tests. The reduction to full orientations and extension to all larger clone sizes are proved in [Example.md](Example.md).
* The same script realizes every labelled triangle-free row on one to four points and compares direct intrinsic witness enumeration against the maximum independent sets of the row. This supplies nonempty genuine families. All three constructions have paper proofs, and none is a candidate at the prescribed extremal order.

Expected output in command order follows.

~~~text
triangle-free graphs, matching equality, missed traces, cube outputs, extra outputs
6229 6145 88461 138103 16070
K4-free six-vertex hosts, marked erasures, raw, genuine, nonempty pools, supported rows
27626 120495 22245 0 3960 360
four-vertex bipartite graphs with pins and deletions 167936
quotient G,H edges/triangles/bare 145/68/24 144/58/28
cycle supports 322 x 322, full orientations 4, h=10 maxima 122 123 122
independent adjacency check: four witnesses, K={x,y}, six far label pairs each
expanded H: 252 vertices, four single-clone contacts jointly bare
two compulsory ends: eight witnesses, xp and xq conflict
realized rows, total intrinsic witnesses 51 97
~~~

## Lean scope

[Exchange101.lean](Exchange101.lean) uses Lean core imports only. Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) compiled the file with warnings as errors. Ordinary and fresh kernel replays passed. Each of the following five declarations in `RamseyRelative.Exchange101` reported no axiom dependencies.

| Declaration | Statement checked |
|---|---|
| `joint` | Farness, independent new rows and triangle freedom of the inserted relation imply legality. |
| `survivors` | For symmetric relations and legal additions, recomputed safety is equivalent to old safety and avoidance of the additions. |
| `backward` | A forward switch with nonempty disjoint old neighbourhoods gives its inverse description, given the indicated membership decisions. |
| `inverse_unique` | Two possible inverses contradict the absence of a one-for-two improvement in a triangle-free graph. |
| `recover` | Two inverse descriptions of the same output imply inclusion of the input traces, hence equality by symmetry. |

For the last three declarations take the vertex type to be the available pool of a fixed fibre. Maximum independence supplies `NoGain`, and the Hall argument supplies the distinct neighbours for a cube switch. Constructing the fibres, proving these hypotheses, counting the recovered traces, the matching arguments and the comparison consequences remain paper results.

## Git verification of the initial report

The initial report has the base as sole parent and seven additions. For its follow-up, including the full branch check, see [BalancedChecks.md](BalancedChecks.md).

~~~bash
base=87c8681278f2e15bf684953322c1deff75651eba
git fetch --no-tags origin refs/heads/research/rr-101-exchange
initial=0228b1c81439e53731ed66bae67b60335dc944fa
git show -s --format=%P "$initial"
git diff --check "$base" "$initial"
git diff --name-status "$base" "$initial"
~~~
