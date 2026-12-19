# H38 mixed root Y(13,4)

Import `order67_lean.host38.Bridge` and open `Erdos151.Order67.Host38`.
The checked endpoint `insert_matches` inserts one vertex at the common
denominator and proves row 557 from graph incidences. `mixed_support`
also packages the objective, mass and initial cap when supplied the
remaining column data. **The general graph-to-placement theorem is open.**
The proof does not establish that every mixed host has such a root.

The target record is (h,a,E,D,e,j) = (38,29,28,33,28,1), X = 101.
`placement_key` checks the singleton mask and the supplied point
(e,D,X,m,c,T,Wcap) = (28,33,101,1,5,5,1378). The record is a fact
about the published table. Identifying a real graph's full record and
its common refinement is a separate task. Here h is the reduced high
count, h₀ the original count, and the threshold H(67) = 14 does not enter
the local estimate. See [manuscript §§1–4, 8–9](../../order67_unified_interval/manuscript/README.md),
[Dependencies.tsv](../../order67_unified_interval/manuscript/Dependencies.tsv)
(nodes compare, middle, coverage, h38) and [BRIDGE38](../audit/ledger.json).

## Graph inputs

All relations are [Reduction.Graph](../reduction/Basic.lean) on Fin 67.
The argument uses the same vertices throughout. Deleted vertices become
isolates and the live domain is tracked separately. `active` is the support
A of the union of all individual minimal witnesses Q. The induced marked
graph on A uses the ambient marks. No equality between Q, the union,
the induced marks or the ambient graph is used.

* [RootGraph.lean](RootGraph.lean) defines `MixedRoot G y`. It needs
  `Cap G`, 29 actives, 30 positives C (vertices incident to ambient marks),
  every individual witness spanning A, and a pure y of degree 13 with four
  neighbours in C. `MixedRoot.no_zero` proves that every user has a bare
  hit into F = N(y). Otherwise that user extends the independent F to a
  safe fourteen.
* [Placement.lean](Placement.lean) defines `Placement G`. It needs
  K₄-freeness, `debt G = 33`, marked degree sum 5 on C outside A, and
  `bareExcess G = 101`. `from_counts` constructs both inputs using
  h = 38, a = 29, low support, individual witness order at least 29,
  one mixed high with marked degree sum 5, the cap, K₄-freeness, D, X
  and the root data. Since all 29 lows are active, C is exactly A plus
  that mixed high. The individual order premise and low support are
  explicit. The latter can now use `WitnessCore.active_low` in the
  [separate witness package](../witness/Core.lean). This module needs
  only the published reduction and certificate imports.
* For these data `caps` proves W ≤ 1378 and W_C ≤ 510. The actives have
  total bare degree 112, the mixed high at most eight, and the other
  37 vertices have width at most 18 each plus twice their bare excess.
  `Card.u` stores Wcap. The mixed marked sum `Point.t` differs from
  `Reduction.potential` = a + E. Spanning and these totals suffice
  without assumptions on E, e, c or the length of a deletion history.
* `actualB G` counts all bare edges internal to C once. `bare_total`
  proves the sum of internal bare degrees is twice that count. The
  initial bound `bare_cap` uses the separate assumption of at most
  14 bare edges internal to A from [Hall38](../../order67_unified_interval/by_high/H38/Hall38.md).
  The mixed vertex adds at most eight. This gives 0 ≤ b ≤ 22 for the
  actual graph count, without fixing b. Only `mixed_support` needs Hall.

## Comparison and direct charge

The construction follows [H38 spanning](../../order67_unified_interval/by_high/H38/spanning/README.md#comparisons-after-deleting-a-pure-closed-neighbourhood).
The four positive anchors cannot all be outside A. The restriction
`inherited G y` keeps the **original marked edges** whose endpoints
survive deletion of y and F. A noncolourable restriction would contain
a minimal witness by `Reduction.exists_minimal`. It would miss an active
anchor. Thus `MixedRoot.colour` supplies one good colouring with no
extra deletion or rebate. `keep` retains all surviving ambient bare edges
and the marked edges of colour false or true respectively. `keep_tf`,
`keep_safe` and `keep_alpha` prove triangle-freeness, safety of each
independent set in the live domain and independence at most twelve
by adjoining y.

[Counts.lean](Counts.lean) counts each edge once by the vertex order.
`handshake` proves the degree sum. `loss` counts deleted incidences
in any subrelation when the open neighbourhood is independent. It
uses exactly one endpoint in F on each removed edge. `squares`
exchanges the two indices of the neighbour sum.

[Comparison.lean](Comparison.lean) uses one unproved numerical input
`Ramsey11`. For any triangle-free relation supported on a live domain T
with independence at most eleven there, its edge count is at least
`floor11 (count T)` for the following orders.

| Order | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Floor | 100 | 109 | 119 | 128 | 139 | 149 | 159 | 170 | 180 | 191 | 203 | 216 | 229 |

The values come from [Terminal.py](../../order67_unified_interval/by_high/H36/Terminal.py),
[Residual.md](../../order67_unified_interval/simultaneous_selection/round5/Residual.md),
[LowerFloors](../../order67_lower/Order67LowerFloors.md) and the strengthened
[propagation](../../order67_lower/Order67LowerOverlap.py). The source check
reproduces the arithmetic with the published updates, including the
[overlap improvements](../../order67_lower/Order67LowerOverlap.md).
The published Ramsey inputs and catalogue arguments remain mathematical obligations.

For either comparison K, `alpha_drop` justifies that premise after a
second closed-neighbourhood deletion at x. `deleted_edges` proves the
removed edge count is the sum of degrees in N_K(x). Summing `one_floor`
over the 53 surviving vertices and using `squares` and `handshake` gives
the required sum of `Root.f` at most zero. `MixedRoot.sizes` gives 26 users
in C and 27 other survivors. `labels` maps their filtered vertex lists
to (degree, floor) pairs. `table_pair` covers degrees 0 through 12.
`both_lists`, `degree_sum` and `neighbourhood` supply the list hypotheses
of [Root.comparison](../certificates/Root.lean) in `apply_comparison`.

[Charge.lean](Charge.lean) applies `colour_fee` to both colours. Slope
41 and β = 100 give (26·367200 + 27·310000) div 82 = 218502 with
remainder 36. Summing and doubling gives four fees. `pair_vol` proves the
two comparison degrees count each surviving bare edge twice at each
endpoint and each marked edge once. `width_loss` restores the deleted
incidences. For an anchor x, write bₓ,hₓ for its bare and marked degrees,
Rₓ for its bare hits in C and pₓ for its neighbours in C.

| Anchor | Charge in `anchorBill` |
|---|---|
| In C | 2000(2bₓ+hₓ) + 400(bₓ+hₓ+Rₓ) |
| Outside C | 4000dₓ + 400pₓ |

`covers_bill` proves the total charge over F is bounded by the decoded
row 557 value. `root557` gives 1000·1378 + 200·510 − 4·218502 = **605992**.
No optimality of the slope or T₁₂ input is required.

## Original and projected numbering

[check.py](check.py) checks [System.table](../../order67_unified_interval/inactive_recurrence/round5/System.py),
[Host.columns](../../order67_unified_interval/by_high/H38/spanning/Host.py)
and [Extract.py](../certificates/Extract.py) against the tracked source
and generated hashes. The first numeric column below indexes the entries
array at `Prices.json.gz[1][2][0][2]`. The projected index promotes
the nine fixed equalities, preserves order within the other equalities
and lower rows, then appends B. Indexing starts at zero. Column 12959
follows 61 vertex and 12,898 private columns after the equality header.
The reconstructed mixed22.json SHA-256 is
`3416cf855ad9d7f51f33d2a5399ce3cff08b191be5ed95041decea5c0e1224ae`.

| Source | Projected | Key | Contribution from y | Value |
|---:|---:|---|---|---:|
| 345 | 2 | Y | one vertex | 1 |
| 346 | 350 | balance | −p | −4 |
| 350 | 5 | x | (bare degree − 9)₊ | 4 |
| 596 | 596 | angle | 2p(d−1) | 96 |
| 586 | 586 | toC(13,4) | −2 users + 2 zeros | −52 |
| 359 | 359 | clip(13,4) | 4 users | 104 |
| 208 | 217 | s(13,4) | positive anchors | 4 |
| 145 | 154 | link(13,4) | pure anchors | 9 |
| 557 | 557 | root(13,4,100) | direct charge | 605992 |

[Column.lean](Column.lean) constructs these terms in source order and
packs them. `column_eq` proves equality with `mixed22.witness` and
`coordinates` checks every index 0–597, including the 589 zero
coordinates and the zero objective. Unprojected source entries may
be nonzero. `scored` recovers −290560 via `mixed_attains`.
[Tests.lean](Tests.lean) swaps 359 and 596. Their prices coincide,
so the score stays the same while both coordinates and the code change.
It also reverses the balance sign, tests the degree boundary, the exact
fee, two copies of the column, and exclusion of a zero denominator.

## Insertion and next consumer

[Incidence.lean](Incidence.lean) proves `edge_double_count` for all
Y(13,4) roots in the host. An edge is counted once and includes both
applicable endpoint charges. `remaining_bound` applies the graph
comparison to the other roots of this type. In [Bridge.lean](Bridge.lean),
`IncidentRest` asks for the exact row 557 entry on the other columns,
namely q times the other vertex contributions minus q times all edge
charges. This is a representation equality. `insert_matches` derives
the lower bound after adding q copies of this vertex. It takes a positive
integer q and `OtherRows` for the other 596 indices, with the vertex's
contribution subtracted from the RHS before scaling.

The next consumer must build a **single list xs** for that same graph and q.
In the mixed system the remaining rows are as follows.

| Projected indices | Required balances or inequalities |
|---|---|
| 0–8 | A, M, Y, e, D, x, T, u, ext with full RHS (29,1,37,33,33,101,5,0,38) |
| 9–110, 111–125, 126–188, 189–251 | a endpoint slots, full private choices, link and s endpoint slots |
| 252–348, 349, 350 | supply, inactive I = 0, balance |
| 351–383, 384–421 | clip, clip2, cnf, diam, fund |
| 422–504 | local, lose, min |
| 505–539 | pin, priv, raw |
| 540–574 | 34 other root inequalities, plus the representation equality at 557 |
| 575–596 | toC, users, angle |
| 597 | objective −2bq |

Rows 0–350 are equalities and 351–596 lower bounds. All RHS after the
first nine through 596 are zero. All the unchanged and adjusted rows must
be proved, including the angle, toC and clip inequalities even though
this vertex's coefficients are known. The mixed table has 168 A, 75 M,
63 Y, 12,898 private, 63 clipping, 8,250 cross and 1,830 Y–Y column
occurrences. The other 62 Y types and all non-Y families need graph
representatives. Construct the common assignment including rational link
interpolation, both diagonal ends, and each needed contact, restoration,
conflict, diameter, orientation and comparison bound. `Rest` also
requires allowed membership for xs, the objective equality and
length(xs) + q ≤ 20000q. `realize` and `mixed_support` then apply.
No global `Supports` premise enters this construction.

With [Full.lean](../certificates/Full.lean) available, instantiate
`allowed := H38.enumerated` and use `H38.witness_listed .mixed` for
the inserted column. Feed the resulting pair to `H38.table_exclusion`.
[Consumer.lean](Consumer.lean) checks that use through the general
`exclude_points` interface. Code equality makes regenerating the five
large table modules unnecessary here. Mixed hosts with no such root
still need coverage. The 46 pure placements at e = 28 need the chain
14 → 6 → 2 and the 18 at e = 30 need the cap 14 system. Each reached
system requires its own cleared list for the **same** b. Previous
projection gates, LINK128, LINK129, the actual placement join and
`H38.exclude_with_tables` for all eligible graphs remain open.

## Reproduction

From the repository root with Python 3.11+ and Lean 4.33.1 on PATH
(or set LEAN to its absolute executable path), run

```bash
python3 -B order67_lean/host38/check.py
```

Starting branch tip `eedfba756acb5a3a456ab20371acb92c81184b0b`
adds the audit to comparison `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`.
The run after fast-forward to `772cc27e5a112d4aeb9a444b081f01e233893834`
took **28.156 s** with Python 3.12.16 and Lean
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The imported inputs are
unchanged from comparison. The driver checks the manifest pins Formal
Conjectures `9097e2f90e66` and Mathlib `0df444a360ea`. Neither package
is imported. It uses a fresh private LEAN_PATH and 28 serial Lean
processes, including the separate exact-type and axiom consumer.
All 45 transitive reports passed. Four were axiom-free, two used
propext, two used propext and Quot.sound, and 37 used just propext,
Classical.choice and Quot.sound. The Python correspondence checks
supply no proofs to Lean. No optimisation, broad build or full table
generation is part of the command.
