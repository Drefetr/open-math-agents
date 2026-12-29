# A common signed three-root core

[Core72.lean](Core72.lean) constructs a finite `Contracts.CoreKit h` for every positive natural number `h`. All three roots see the same nine vertices. The same ten unordered pairs form each rim. Every signing of the nonroots fixes all ten signs up to one global inversion. The construction keeps the reference, every sender and every centre on the same old vertex type throughout.

The source commit is [443761377a77f9f7e604d3e474b506a41a76d6e2](https://github.com/Drefetr/open-math-agents/commit/443761377a77f9f7e604d3e474b506a41a76d6e2). Its sole parent is the refreshed `research/rr-60-synthesis` at `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the requested reference. The assigned branch `research/rr-72-core` was absent at the start. All additions are confined to `RamseyRelative/Parallel/72-core/`.

## Using the result

Import `Core72`. Names below are in `Price58.R6`. The following declarations give the concrete, existential and assembly interfaces.

```lean
#check Price58.R6.core72
-- (h : ℕ) → 0 < h → Contracts.CoreKit h
#check Price58.R6.core72_exists
-- (h : ℕ) → 0 < h → Nonempty (Contracts.CoreKit h)
#check Price58.R6.makeCore72
-- Contracts.MakeCore
```

* `core72` and `core72_exists` have only the positivity premise. The finite adjacent sender is supplied by `adjacent_negative` from 71, which uses 70. The choice of a sender and of a signing is classical.
* `makeCore72` has the precise type `Contracts.NegativeSender → ∀ h, 0 < h → Nonempty (Contracts.CoreKit h)`. It uses that input itself. The record requires a finite decidable type, a four-clique-free graph, a path x–y–z with nonadjacent tips, a signing and opposite colours on xy and yz in every signing. If the tips were equal, symmetry in the given signing would contradict forcing. No assumption on bare edges or the other common neighbours is used.
* `Core72.kit n h pos` accepts the equivalent ordered three-vertex input `Negative72`. Use `Core72.ofContract` for 76's record or `Negative.Sender.toNegative72` for 71's predicate. The result contains a graph `Q` on `M ⊕ Fin 3`, free roots, four-clique exclusion, a triangle, `Walk.Signing Q` on the nonroots, a link and `Walk.Signals Q h link`. The input graph is never replaced by a different witness in the parametric construction.

The following is a checked use of the unconditional interface.

```lean
import Core72
open Price58 Price58.R6 Price58.Walk Finset Sum

example (h : ℕ) (pos : 0 < h) :
    ∃ C : Contracts.CoreKit h, Ten C.Q ∧
      (∀ v, bareCount C.Q univ v = 0) ∧
      (∀ a b x y, rim C.Q a x y ↔ rim C.Q b x y) ∧
      (∀ a, ¬ Signable (frozen C.Q (insert (inr a) (univ \ roots C.M)))) := by
  let n := Classical.choice negative72_exists
  exact ⟨core72 h pos, Core72.ten _ pos, Core72.no_bare n pos,
    fun a b x y => (Core72.common_rim n pos a x y).trans (Core72.common_rim n pos b x y).symm,
    Core72.one_root _ pos⟩
```

## Proof

1. [Glue72](Glue72.lean) glues a finite family along induced interfaces. The base is the left summand. A private point in piece i receives a label in the fibre over i in the right summand. The unused labels for identified points are isolates. Both the base and each piece remain induced. Any clique of at least two vertices containing a private point belongs to its piece. Thus four-clique exclusion and compatible local signings pass to the union. Colours need agree only on actual shared edges.
2. [Chain72](Chain72.lean) glues N negative constraints onto the N consecutive triples in the path on N+2 vertices. The first and last edges agree for N = 6 and disagree for N = 7. These are paths of **seven and eight edges**, respectively. Inverting local colours extends either allowed assignment. The whole path is induced by `chain72_path`, including the distance-two nonedges. A private vertex in piece i has level i+1. Every edge changes level by at most one, since the tips of each triple are nonadjacent. The two endpoint sets differ by at least four levels. `Distant72.distance` proves the lower bound for every walk between them.
3. [Rim72](Rim72.lean) supplies the triangle-free graph on the common nine labels and one disjoint reference edge. The reference is true and the rim colours are `FiveIndex.present false i`. [Core72](Core72.lean) attaches one sender per element of `Fin 10 × Fin h` along its four boundary vertices. A private vertex cannot see both signals. No sender uses a root. Only after gluing are the three independent roots adjoined, each seeing precisely the nine labels.
4. Each `Senders.copy` is a spanning subgraph with isolates off the embedded piece. `Common72.apart` treats any two distinct indices. Restricting a signing of a single copy proves its constraint. `FiveIndex.separate` gives uniqueness of the index even after reversing the pair. `Common72.reference` identifies the reference, polarity and individual copy graphs for either order.
5. [Thin72](Thin72.lean) removes bare edges using `Walk.frozen Q univ`. The rim edges lie in root triangles. Reverse a sender's two signals and use `Senders.centres` with the supplied signing and positivity to see that the reference edge also lies in a triangle. Every triangle of a copy survives, so every signing on the retained copy still obeys its original forcing theorem. `Core72.copy_edges` describes the exact restriction in both orders. `Core72.all_marked` and `Core72.no_bare` show that this final core contributes zero internal bare contacts.
6. `Core72.centres` applies 58's lemma to the retained copies. For every signing, side and rim pair there is a finite set of at least h different common neighbours with both legs opposite the rim on that side. `Core72.ten` gives five clauses of each sign, minimal inconsistency and one phase across the three roots. `Core72.one_root` gives the obstruction at any one surviving root.

## Transport and scope

[Transport72](Transport72.lean) uses `CoreEmbedding G K f`. It requires an injection f on the old labels, induced adjacency under `Sum.map f id`, and every marked old endpoint of K to be in the image of f. These premises permit exterior bare edges. They imply exact preservation of marks, bare edges and root rims. Every copy is transported as its image with isolates elsewhere.

For any supplied `Contracts.CoreKit` and such an embedding into a finite larger graph, `Core72.transport` gives independent roots, four-clique exclusion, a signing and signals for the actual `imageLink`. The embeddings for supplied `Contracts.LayerKit` and `Contracts.OuterFrame` follow from their own fields by `Core72.layer_embedding` and `Core72.outer_embedding`. For example, the following also compiles after the import and opens above.

```lean
example {h m : ℕ} {V : Type} [DecidableEq V] {D : Design V h} {C : Contracts.CoreKit h}
    {L : Contracts.LayerKit C} (F : Contracts.OuterFrame D L m) :
    Nonempty (Signing F.G) ∧ Nonempty (Signals F.G h F.p.link) := by
  rw [F.link]
  exact (Core72.transport C (Core72.outer_embedding F)).2.2
```

This component supplies the core. The private layers, class construction, exterior surplus and complete host realization still require the other components. There is no claim here of `Walk.Realised`, an exact price, or a result for arbitrary minimum deletion sets.

## Pins and verification

| Input | Git commit | Staged content |
|---|---|---|
| 58-audit | `d387151802181d2f64e2ba4bb207ea3619ef379e` | Entire directory, kept separate for the original check |
| 70-partite | `b04a3f7678a0f04d8a0deef312ff1a55879a50b0` | `Partite70.lean` |
| 71-negative | `49b208726eb91ff66de7c16195fd9685207c13e0` | `Negative71.lean` |
| 76-assembly | `44291322ce6f39f10d31a222cea50eaa291fb119` | `R6Contracts.lean` only |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` | Matching Lean, Lake and leanchecker |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` | Clean checkout and dependencies from its manifest |

A separate temporary compatibility test imported this source with `NegativeContract71` from `60eb1d0e0464b3f8a318a0646bf192a81b437d6a` and `Transport76` from `c35eda612a1acef1d472f8ab45da75b3739ac8c3`. The composition below compiled and passed individual kernel replay. These later modules are optional and are outside the audit import graph.

```lean
import Core72
import NegativeContract71
import Transport76

open Price58.R6
example (h : ℕ) (pos : 0 < h) : Nonempty (Contracts.CoreKit h) := by
  obtain ⟨s⟩ := Negative.makeNegative amplify
  exact makeCore72 s h pos
```

The original 58 check ran in isolation. Its output was byte-for-byte identical to the pinned `Lean.txt`, including 28 axiom checks and the fresh kernel replay of `Audit58`. [Replay.txt](Replay.txt) records the separate build of 72. [Audit72](Audit72.lean) contains both `#check` and `#print axioms` for all 100 public declarations, including 63 theorems. The replay checks the full ordered list against the source and allows only subsets of `propext`, `Classical.choice` and `Quot.sound`. Warnings are errors. Every local module is replayed individually, then `leanchecker -v --fresh Audit72` replays the transitive imports.

Run with Bash, Git, GNU coreutils, Python 3, the pinned toolchain on PATH and a prepared mathlib checkout. The additional mathlib imports over 58 are `Mathlib.Combinatorics.HalesJewett`, `Mathlib.Data.Fintype.Pi` and `Mathlib.Data.Fintype.Sigma`. The example prepares those caches along with 58's imports. Run from the fork with this branch checked out.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/72-core
math=/absolute/path/to/mathlib
git fetch --no-tags origin research/rr-58-audit research/rr-70-partite \
  research/rr-71-negative research/rr-76-assembly
audit=d387151802181d2f64e2ba4bb207ea3619ef379e
mapfile -t imports < <(git grep -h '^import Mathlib\.' "$audit" -- \
  'RamseyRelative/Parallel/58-audit/*.lean' | awk '{print $2}' | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}" Mathlib.Combinatorics.HalesJewett \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Sigma)
bash "$d/replay.sh" "$math" --with-58 | tee /tmp/rr72-replay.txt
diff -u "$d/Replay.txt" /tmp/rr72-replay.txt
```

Omit `--with-58` to skip only the standalone 58 check. The build of 72 always compiles its dependencies from pinned sources in a new temporary directory. All timeouts and missing dependencies fail the script. No project binaries, alternative imports or modified dependency sources are required.
