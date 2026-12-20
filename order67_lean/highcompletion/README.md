# Fixed-count completion for the original order-67 host

Use `order67_lean.highcompletion.HighCompletion` for the construction or
`order67_lean.highcompletion.Transport` for the full interface. Both use
`Erdos151.Order67.HighCompletion` with `Reduction` and `Exterior41` open.
All graphs are spanning on the original `Fin 67`.

## Entry point

```lean
def HighClosed (H : Host) : Prop :=
  ∀ x y, high H x → high H y → ¬ Gap H x y

structure Extension (G H : Host) : Prop where
  path : Reach G H
  sub : Sub G H
  bare : ∀ ⦃x y⦄, Bare G x y → Bare H x y
  safe : ∀ S, Safe H S → Safe G S
  k4 : K4Free H
  cap : Cap H
  marked_eq : marked H = marked G
  high_eq : high H = high G
  highCount_eq : highCount H = highCount G
  closed : HighClosed H

theorem completeHigh (G : Host) (k : K4Free G) (c : Cap G) :
    ∃ H : Host, Extension G H
```

Choose `obtain ⟨H, s⟩ := completeHigh G k c` once before introducing the
row index. Given `bad : ¬ Colourable (marked G)`, use `s.noncolourable bad`
on H. No hypothesis on the high count, signing, diameter or minimum host
degree enters the construction. No choice of a canonical H is required.

`Reach.step` tests high eligibility in G and the gap in the current host.
`Reach.new_edge` proves that every added edge has two original high endpoints
and stays bare. Thus the low adjacency and bare rows are unchanged, and the
high predicate agrees at each step. The proof minimises the natural number
of missing ordered pairs among reachable hosts. `step_strict` proves
distinctness, strict growth in unordered edges, and strict decrease of that
measure. For distinct highs the exact disjoint alternative is
`Bare H x y ∨ Common H x y`. The equivalence `HighClosed.bare_iff` identifies
the bare case with absence of a common neighbour. On a missing high pair
`s.closed.common hx hy ne miss` gives `∃ z, H.adj x z ∧ H.adj y z`.

## Labelled transport

For `s : Extension G H`, `v : V`, `lo : ¬ high G v`, `Q : Host`,
`S : Set67` and `q : Nat`, these are the public conclusions.

| Application | Result |
|---|---|
| `s.low_adj lo` | `H.adj v = G.adj v` |
| `s.low_bare lo` | `Bare H v = Bare G v` |
| `s.low_degree lo` | `degree H v = degree G v` |
| `s.low_bareDegree lo` | `bareDegree H v = bareDegree G v` |
| `s.witness_iff Q` | `Witness H Q ↔ Witness G Q` |
| `s.inherited_eq S` | `inherited H S = inherited G S` |
| `s.live_eq S` | `WitnessCore.live H S = WitnessCore.live G S` |
| `s.active_eq` | `active H = active G` |
| `s.supportSize_eq` | `supportSize H = supportSize G` |
| `s.J_eq` | `Lower33.J H = Lower33.J G` |
| `s.exc_eq` | `Lower33.exc (Lower33.J H) = Lower33.exc (Lower33.J G)` |
| `s.inducedExcess_eq` | `inducedExcess H = inducedExcess G` |
| `s.crossing_eq` | `crossing H = crossing G` |
| `s.debt_eq` | `debt H = debt G` |
| `s.orderFloor_iff q` | `WitnessCore.OrderFloor H q ↔ WitnessCore.OrderFloor G q` |
| `s.rankBound_iff` | `Lower33.RankBound H ↔ Lower33.RankBound G` |

`s.active_low a` gives `¬ high G v` from `a : active G v`. High degrees
may increase. Keep bare labels from H when restricting it. The inherited
graph restricts the ambient marks. In particular, every mark inside the
union of supports belongs to J, including marks absent from all individual
witnesses. `induced_eq_exc k` proves
`inducedExcess G = Lower33.exc (Lower33.J G)`. The signed induced excess
is e. The separate signed count `crossing G` counts each crossing mark
once from its active endpoint. `s.fullExcess_eq` preserves their sum E = e + m.

## Simultaneous rows and transfer

```lean
theorem simultaneous {ι : Sort u} (G : Host) (k : K4Free G) (c : Cap G)
    (bad : ¬ Colourable (marked G)) (row : Host → ι → Prop)
    (build : ∀ H : Host, Extension G H → ¬ Colourable (marked H) → ∀ i, row H i) :
    ∃ H : Host, Extension G H ∧ ¬ Colourable (marked H) ∧ ∀ i, row H i

theorem excludeAt {h : Nat}
    (exclude : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      HighClosed H → highCount H = h → False)
    (G : Host) (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (marked G))
    (eq : highCount G = h) : False

theorem lower33_of_cases
    (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False)
    (middle : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      HighClosed H → 26 ≤ highCount H → highCount H ≤ 32 → False)
    (G : Host) (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (marked G)) :
    33 ≤ highCount G
```

`Consumer.lean` imports the public modules and checks the types. Its
`oneHost` instantiates `simultaneous` for every retained set S on one H.
It transports a supplied individual order floor on the ambient host.
It gives no order floor for a separately recomputed deletion host.
Lean 24 can use `live_eq` and `inherited_eq`, Lean 25 can apply `excludeAt`
and the excess equalities, and Lean 26 can fix H before all selections.

There are no outstanding inputs to completion or its invariants. To use
`lower33_of_cases` as the first argument of `Threshold.combine`, supply the
endpoint through 25 and the fixed-count exclusions at 26–32. Density,
selection and deletion inequalities, numerical floors and row coverage
remain separate. No exterior catalogue input is assumed here. The optional
`Exterior41.original_floor30` route at 30 or more highs requires a common
catalogue with `privateGroups`, `failure`, `survival` and `prices` on the
qualifying fully completed hosts specified in that theorem.

## Sources and checks

- `order67_lower33/Order67Lower33.md` §1 and
  `order67_lean/lower33/{Lower33.lean,Lower33-Audit.md}` give the fixed-count
  problem, induced graph and excess. The historical counterparts are
  `Order67G11Spare.lean` and `preserve_spare` in
  `Order67G11TwentyFiveAssembly.lean`. No historical Mathlib file is imported.
- `order67_lean/reduction/{Basic,Completion,Degrees,Finite,Stages,Host,Invariants}.lean`
  supply the graph model, gap lemmas, termination and active support.
  `Reach.fills` reuses the existing path proofs of mark and safe-set transport.
- `order67_lean/witness/{Restriction,Counting,Core}.lean` supply inherited
  labels, individual order and active lowness. `exterior41/{Selection,Edges}.lean`
  under the same parent supplies the host vocabulary and unordered edge count.
- `Boundary.unrestricted_changes_count` constructs a five-leaf star with
  isolates. It is high-closed and has a gap from the centre to an isolate.
  Filling that gap raises the high count and is unreachable by permitted
  steps. This test concerns the fill rule alone and assumes no safe-set cap.

The initial research tip was `08d6ae0c445c50623651dec4d40955f84c3c9d5a`,
21 commits after `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`. All 35 imported
sources match the latter revision byte for byte. From the repository root run

```sh
python3 -B order67_lean/highcompletion/check.py
```

The driver accepts `LEAN` as the path to Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It checks a SHA-256 digest of
the imported sources, prints the full source digest, and rebuilds 39
modules serially with warnings as errors and a private temporary output
directory. All 37 theorem reports pass the allowlist of `propext`,
`Classical.choice` and `Quot.sound`. No external enumeration is used.
