# Lean 13 · Failed blue prescriptions

**Conditional result.** Two finite coverage theorems are still open. Everything from those premises to the second field of `Exterior41.Inputs` is proved in Lean, including the numerical rejection of the 1,001 listed graphs. No external computation is a proof term.

The live baseline was `02424758be60e12bb98985a76fb1b838c0d8c092` on `research/order67-ten-high`. The checkout was fast-forwarded to `2746c6e9dcff5eba1873382b86a20ce4f1bf4e73` to incorporate the new R13 modules. The historical comparison is Round 17 at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. The live entry point is `order67_lean.exterior41.Exterior41`. All declarations here use `Erdos151.Order67.Failure` and the existing spanning relations on `Fin 67`.

## Consumers

Import `order67_lean.failure65.Failure65`. For example, the following is checked in the separate importing consumer.

```lean
namespace Erdos151.Order67
open Reduction Exterior41 Failure

example (a : PositionCensus) (b : StarCoverage) (G : Host) :
    ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q :=
  Failure.failure a b G

example : PositionCensus → StarCoverage → ∀ Q : Host, Failure65 Q :=
  Failure.generic

end Erdos151.Order67
```

* `prescription` works directly on a K₄-free graph K admitting a good unrestricted colouring. If X is triangle-free, has size at most nine and cannot have all its existing edges blue, then `130 ≤ twice K`.
* `generic` supplies this for every subgraph requested by `Failure65 Q`. There is no witness, order, cap or high-count condition in that theorem. `failure` takes the exact arguments expected by the second field. `Consumer.lean` checks assembly with the other three fields supplied separately.
* `starts` applies `Exterior41.loss_budget`. `delete58` is the unordered-edge conclusion on an induced restriction excluding the deleted centre and containing its prescribed set. Only the upstream numerical estimate `edge_bound caps small` needs order at most 26. The prescribed set size uses the caps and minimality. The unrestricted colouring comes from deleting a vertex of Q and restricting further.
* **Lean 16** can fill `Floor125.GraphInputs.prescription` at M ≤ 124 with `fun Q _ _ _ _ => Failure.generic a b Q`. The consumer checks this for any cap predicate. The next use is `Floor125.remainder_exists` in `floor125/Joint.lean`. For the stronger deletion limit, pass `Failure.generic a b Q` to `Failure.allowance` with an independent proof of `edges Q ≤ 123`. This gives `edges Q - edges K ≤ 58` also at order 27. The argument still needs the subgraph, clique, colouring, triangle, size and failed-prescription hypotheses on K. It makes no claim that a noncolourable Q itself is colourable. At M = 124 the numerical subtraction gives 59.

## Open coverage theorems

1. **`PositionCensus` in Orient.lean.** For each symmetric, loopless, K₄-free Boolean adjacency matrix on `Fin 11`, give a function accepted by `Orient.accepts` or a bijection identifying the graph with a member of `exceptions`. Self means no head. For a blue edge with two heads the test requires a cross adjacency, which gives a triangle in the four positions. `orientation_sound` transports this alternative to the actual induced graph. The historical sources are `order67_exchange45/exchange.cpp`, `order67_exclude45/residual11_exc.txt` and Round 4 `Sparse.md`. The missing proof includes completeness up to isomorphism and all successful head choices outside the list. There is no separate ten-position census premise.
2. **`StarCoverage` in Stars.lean.** For every supported outside root of degree eight or nine in a closed, minimal failure with eleven outsiders satisfying `Small`, produce a member of the appropriate projected table satisfying `Fits`. A row must have the actual numerical signature and offer the required common-X possibilities at every incident outside position. The same row serves all these positions. No X vertex is light. The missing step is proving that the actual marked links have these projections. It includes the local screens and the exhaustive link enumeration in Round 3 `Seeds.py` and its dependencies. See [Replay.md](Replay.md) for the exact sources and a way to omit redundant screens.

An alternative entry in `Root.lean` is `star_of_roots : RootCoverage → StarCoverage`. This sufficient local statement has no failure, minimality, order or edge-budget hypothesis. `Critical.rootTests` proves all its inputs. This route uses four small files from the sibling `r13survival` directory at the reconciled commit. The main theorem in `Failure65.lean` can still be imported without them.

| File | Checked contribution to the remaining link calculation |
| --- | --- |
| `Local.lean` | `patch` and `Critical.obstruct` cover changes at any set of outside centres, including deletion of a single light-light edge. `Critical.blocked` works for every prescribed colouring after root deletion. |
| `Two.lean` | `Critical.codegree` proves the upper bound d − 4. `Critical.light_codegree` sharpens it to three on a light-light edge. The two-star argument uses the R13 middle and flexibility lemmas and keeps both centres outside X. |
| `Endpoint.lean` | `Critical.fixed_pair` deletes the edge between two outside centres. `Critical.endpoint` proves the endpoint obstruction for both colours and all projected words on the same fixed exterior. |
| `Pair.lean` | `Critical.pair_test` gives a nonempty family of blocking words stable under every allowed pair. `Critical.pair_survive` works for every finite schedule of outside light-light pairs, including repetitions. The equality away from both centres preserves the prescription. |

To finish `RootCoverage`, cover the unlabelled eight- and nine-links, transfer these semantic family tests to their finite encodings including all admissible permutations and designated words, and certify that the surviving masks and choices of X give the listed rows. The relaxed replay avoids needing a diamond or price theorem on this route. These remaining graph-to-table steps are independent of the already checked numerical rejection of eleven-position masks.

## Checked argument

### Minimisation and movement

`Minimal.lean`, `Interchange.lean`, `Budget.lean` and `Move.lean` implement the first part of Round 11 `Proof.md`. Write W for the supported vertices outside X, w for their number, b for the number of edges in X and c for the crossing count. This is the support of the individual failing subgraph. It need not be the active union of witnesses.

* Minimise by edge count with X fixed, allowing deletions in X. `trim_iff` removes prescribed isolates for all future subgraphs. Unrestricted colourability passes down. Colour interchange forces b ≥ 2, and separate colouring of disconnected pieces gives c ≥ 1.
* A cut with at most one uncut link edge restores an outside vertex by `WitnessCore.restore_vertex`. The restored colouring agrees on all old edges. The seven-position cut lemma gives degree at least eight. Restoring an edge touching W gives the two-common-neighbour condition.
* At most 64 edges gives `8w + 2b + c ≤ 128`, hence w ≤ 15. Equality w = 15 gives `2b + c ≤ 8`, so at most eight vertices of X are supported. The support has size at most 23 in every case.
* Move a vertex seeing no X edge into X and minimise again. The measure `count (free K X)` strictly decreases even if the moved vertex becomes isolated. Before a move from w ≥ 11 at most twelve prescribed vertices are live, so each enlarged prescription has size at most thirteen. The reduction stops at w ≤ 10 or when every outside vertex sees an X edge.

### The four-edge boundary comes first

`Five.lean` and `Labels.lean` give b ≥ 4 in the closed case by labelling outsiders with seen edges and pulling back a blue five-cycle. Now c ≥ 2w. Consequently w ≤ 12 and equality requires 64 edges, b = 4 and c = 24.

`Critical.four_boundary` excludes b = 4 whenever c ≤ 2w + 5, including w = 12. This step uses no link census. Each prescribed leaf costs at least two contacts that cannot be either endpoint of the row's chosen label. Otherwise the spoke colours determined by adjacency to the parent restore the leaf with its prescribed edge blue. The contacts for distinct leaves are disjoint. At most two leaves remain. `four_shape` identifies a square or four-edge path up to isolates. In the path case at most one outside vertex sees both internal centres at distance two. `square_blue` and `path_blue` give the two explicit pullbacks. See `Leaf`, `Leaves`, `Shapes`, `ShapePath`, `Colour` and `Boundary`.

For eleven outsiders `Critical.frontier` gives e(W) + c ≤ 60, improved to 59 if e(W) ≥ 33. This already excludes the two historical pairs with e(W) = 33 and c ≥ 27.

### Ten or fewer outsiders

`Head.lean` proves the three row conditions and their extension to the graph. `Padding` adds genuinely unused positions up to eleven. If heads fail, `ten_shapes` uses the same orientation premise. The kernel filters the list to eleven codes admitting an isolate. `Isolate`, `DecodeTriple` and `DecodeJay` check the two possible shapes after dropping one isolate.

For the complete tripartite base and an extra position, `Side`, `Cost` and `Triple` give at least 27 internal, 10 prescribed and 28 crossing edges in a failure. For the subdivided-edge configuration `Jay` supplies the extension. `ten_extension` therefore covers the enlarged set through size thirteen **under the 64-edge budget**. It does not require a stronger budget-free ten-position result.

### Eleven outsiders

`Transport`, `Project`, `Tag` and `Charge` transport edges, degrees, light masks, common-neighbour counts and costs under a single enumeration. `pop_count` checks the low eleven bits on all 2,048 masks. The tag for light status l, common-W count a and common-light count b is `1 << (3*(l + 2*a + 12*b))`. Sum tags over the outside neighbours of each root. A collision only enlarges the allowed set. The common-X count is symmetric.

`Profiles.lean` contains 395 and 2,708 augmented rows for 386 and 2,637 distinct numerical signatures. The four low bits record possible offers. Bits 0 and 1 allow positive common-X count at a light position with (a,b) equal to (3,1) and (2,0) respectively. Bits 2 and 3 allow zero at a nonlight position with the same respective pairs. `eight_table` and `nine_table` check the compressed lookup modulo 65,521 and the three implications used by `Last.lean`. Only the implication from membership to a set bit is needed.

`Enumerate` and `Scan` branch on the light status of every eligible position. For internal degree d, light requires d ≤ 6 and costs 8 − d. Nonlight costs at least max(2, 9 − d). A missing nine-signature costs one extra at a nonlight position with d ≤ 7. The coverage proof `explore_sound` accounts for the exact remaining budget. The extractor counts 27,716 affordable visits. `Batch00` through `Batch19` check 99 groups with kernel reduction, combined by `Failure.verified` in `Cert.lean`.

The one explicit exception to the rejection callback is (4477199927680392, 505). It has e(W) = 32 with exactly 28 contacts affordable. Tightness gives degree nine at positions 1 and 9 and degree eight at 4. The first two rows force zero common X on their respective edges to 4. The row at 4 cannot accommodate both zeros. `last` and `check_sound` finish this case under the same star premise. The proof uses these three implications in place of the full iterative support algorithm from `Eleven.py`.

## Reproduction and tests

From the repository root, with the pinned binary on PATH or specified in `LEAN`, run

```bash
LEAN=/tmp/l03pin/bin/lean python3 -B order67_lean/failure65/check.py
```

The script checks Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, rebuilds the Init-only dependency closure serially in a private temporary directory with warnings as errors and checks `Consumer.lean`. Set `KEEP_FAILURE65=1` to retain the build. The twenty separate batch modules bound peak memory. No broad project build is required.

* `Tests.empty_iff` proves precisely what an empty prescription demands. `unrestricted_test` exhibits failure on a six-clique, which also violates K₄-freeness. It tests the premise in isolation.
* `extension_test` uses a K₄-free triangle 012 and pendant edge 13 with X = {0,1,3}. Deleting 01 leaves 13 prescribed. The chosen old colouring cannot extend while retaining every old colour. Changing 02 instead gives a valid prescription. `mutation_test` restores an inside centre with a good colouring that preserves all old edges yet violates 01.
* `Orient` rejects all-blue heads on a triangle and a conflict on a path. `Enumerate` exercises budget boundaries. `Consumer` tests 123 versus 124, both archived boundary codes, and the surviving mask before reverse matching.

For the deterministic source and certificate checks, run

```bash
python3 -B order67_lean/failure65/Extract.py
python3 -B order67_lean/failure65/replay.py --relaxed
```

The source comparison needs a Git object store containing the manuscript bundle and its two bases `96ac27ea986b23e75eeb0a1afb66978af37bc26c` and `5e293561975f2316af44f4aab2c2822dc96a08ac`. `replay.py` pins the bundle SHA-256 `40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b` and all nine historical files. The archive is recovered in temporary storage. `Extract.py` compares the generated data sections of `Codes.lean`, the batches, `Cert.lean`, `Tables.lean` and `Profiles.lean` byte for byte and prints hashes. Use `--write` only to regenerate those files. Lean checks the numerical statements about the committed constants independently of this reconstruction.

[Replay.md](Replay.md) includes the independent fresh orientation census over 138,892,304 graphs, the historical fixed-point replay, source hashes, timings and an input mutation. These experiments provide external evidence for the remaining premises.

### Recorded checks

The clean 94-module build before the R13 additions took 347.98 s. After fetching the sibling files, the focused serial build included 101 modules and all 132 printed transitive axiom reports passed. The final rerun rebuilt the affected modules, the theorem, tests and importing consumer in 9.84 s using the unchanged dependency cache. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The post-fetch extraction matched all 24 generated files. The replay including the relaxed comparison took 33.41 s on the shared host.
