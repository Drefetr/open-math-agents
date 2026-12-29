# Inputs and replay

## Provenance

The refreshed head of `research/rr-94-synthesis` was [87c8681278f2e15bf684953322c1deff75651eba](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba), also the requested pin. Its tree is `05d868069cad3235d1ec9783d77e9770db1e0292`. The source remained there at the prepublication refresh. Direct Git transport failed TLS verification. The GitHub connector supplied the Git objects for an isolated sparse checkout, including a local reconstruction of the commit and the ancestor trees of this path verified by Git object hashes. No full clone or import of the participant branches was needed. The destination branch `research/rr-103-incidence` was absent before creation at this commit. The only additions are under `RamseyRelative/Parallel/103-incidence/`.

The following pinned papers were read directly, with their exported text checked against the Git blob IDs.

| Study | Files |
|---|---|
| [94-synthesis](https://github.com/Drefetr/open-math-agents/tree/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis) | README.md, Checks.md, Bridge.md |
| [37-descent](https://github.com/Drefetr/open-math-agents/tree/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent) | Incidence.md |
| [64-thick](https://github.com/Drefetr/open-math-agents/tree/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick) | Degrees.md, Surplus.md, Wheel.md |
| [78-return](https://github.com/Drefetr/open-math-agents/tree/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return) | README.md, Returns.md, Packing.md |
| [79-tips](https://github.com/Drefetr/open-math-agents/tree/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips) | README.md |
| [82-incidence](https://github.com/Drefetr/open-math-agents/tree/584d471f57afe5082057864ff2a36494340a0f9a/RamseyRelative/Parallel/82-incidence) | README.md, Matching.md, Source.md, Sink.md |
| [83-deficit](https://github.com/Drefetr/open-math-agents/tree/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit) | README.md |

## Scope of the checks

* The graph arguments are paper proofs. The incidence proof uses the matching reductions in 82 and the Pfaffian brace classification identified in [Wheel §1](Wheel.md). The matching bound uses the Tutte–Berge formula for the graph on the actual supported vertices. The order theorem uses the intrinsic minimal-witness input of [94 §1](../94-synthesis/Bridge.md), including excess at least sixteen, and the row arguments in 83. These dependencies have not been formalized again here.
* [Incidence103.lean](Incidence103.lean) imports Init. In namespace `Erdos151.Incidence103`, `envelope` proves the two inequalities for the explicit row function, `aggregate` sums them on an arbitrary list of legal rows, and `order_ceiling` derives order at most 58 given the support size bound, excess, hub and bare inequalities and the one summed graph inequality. The extension table is encoded as a function. Its application and the construction of the rows from a graph are paper steps. The table proof uses kernel reduction with `decide`.
* [check.py](check.py) computes the two maxima independently of Lean. It varies extension counts, numbers of covered leaves and exclusive incidences, then checks the order contradiction. It also checks the exact star summation by direct exterior choices, actual deletion unions and extension of every ambient-safe set on 16 small graphs. These are controls for the averaging identity. They do not model minimal failures.
* [wheel_check.py](wheel_check.py) verifies the Fano hexagons by complementary matchings. For the last planar representative argument it enumerates labelled port orders and minimizes cyclic distances with a shared representative. The paper proof covers this case independently. No nonexistence result rests on a graph search.

## Commands and results

From the repository root, use Python 3 with assertions enabled and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) on PATH. Outputs other than the terminal transcript are temporary.

~~~bash
set -eu
cd RamseyRelative/Parallel/103-incidence
python3 -B check.py
python3 -B wheel_check.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$work"
lean -j2 -DwarningAsError=true -o "$work/Incidence103.olean" Incidence103.lean
leanchecker -v Incidence103
leanchecker --fresh -v Incidence103
~~~

The two rows of maxima at witness degrees eight to twelve were $(484,456,434,397,368)$ and $(476,450,430,395,368)$. All 35 degree triples passed, leaving no order at least 59. The star controls checked 6,988 oriented choices. The Fano check found 28 central hexagons and checked all 14 markers and 21 flags. The four cyclic upper bounds were 18, below the required 24.

Compilation with warnings as errors and replay of the module declarations passed. The axiom reports for `envelope` contain only `propext` and `Quot.sound`. The other two reports also contain `Classical.choice`.

## Follow-up on simultaneous pairs

The follow-up starts at the verified published head `b73e46986a533695c6084de5ced0a17ba2079a2c` of the same branch. The source was still at the original pin on refresh. [Pairs.md](Pairs.md) contains the paper arguments, including the two ordered packing bounds and the re-pairing test. No decisive exhaustion is used. The order inputs are the small payments of 94 and comparison strictly below the failing cap.

[Pairs103.lean](Pairs103.lean) imports Init. In namespace `Erdos151.Pairs103`, `active_paid` proves one orientation of the repeated endpoint charge from adjacency, triangle marking and individual ambient lifting. Apply it in both directions. `simultaneous` proves ambient safety of the union under individual lifting, safety of the roots and the cross-tip exclusion. The counting of distinct repetitions, intrinsic transfer, row construction and Ramsey application are on paper.

[pairs_check.py](pairs_check.py) constructs the three graphs of §5. It checks connectivity, link oddness, absence of triangles in links, all edge multiplicities, the four maximum independent link sizes, the pair deletions and the joint union. For a separate lower bound it packs disjoint intact link triples after the compulsory labels. The graphs are controls for the local claim only.

~~~bash
set -eu
cd RamseyRelative/Parallel/103-incidence
python3 -B pairs_check.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_NUM_THREADS=2 LEAN_PATH="$work"
lean -j2 -DwarningAsError=true -o "$work/Pairs103.olean" Pairs103.lean
leanchecker -v Pairs103
leanchecker --fresh -v Pairs103
~~~

The graphs have 1665, 1754 and 1843 vertices. Both pair losses are nine throughout. The joint lower bounds of $11+6,12+6,13+6$ match the deletions of 17, 18 and 19. The previous Python controls passed again. Compilation and both replays passed. For each of the two new theorems the axiom list is `propext`, `Classical.choice`, `Quot.sound`.
