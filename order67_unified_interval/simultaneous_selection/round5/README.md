# Original 33 highs excluded in the noncolourable branch

**Conditional computer-assisted theorem.** Under the historical order-67
inputs, a K₄-free graph with no safe fourteen and no good red/blue
colouring of its marked edges has **at least 34 original highs**.
A good colouring has no monochromatic triangle. A high has at least
six ambient bare neighbours. All restrictions inherit the labels.
The colourable safe-set branch is separate. The result does not settle
Erdős 151.

All 53,860 transports of the 92 original IDs fail, including all 42,741
zero-cut transports. The key extra ingredient is a prescribed-path
bound **on one critical witness**. It combines with a count of copies
of exterior edges across three selections on the original host.
The joint X test alone still admits every transport.

**Follow-up.** [Concurrent.md](Concurrent.md) adds the greedy deletion
bound and the separate comparison with three concurrent streams. For
integration use [GreedyCuts.csv](GreedyCuts.csv) in place of the initial
RecordCuts, and [Greedy26.csv](Greedy26.csv) as an additional partial
rule when accepting the order-26 theorem. The original 33-high exclusion
is independent of these imports. The additional checks run with
`python3 -B simultaneous_selection/round5/Greedy.py` followed by
`python3 -B simultaneous_selection/round5/Concurrent.py` from
order67_unified_interval.

## Proof and historical coverage

Use the [historical lower bound](../../../order67_lower33/Order67Lower33.md)
for H₀ ≥ 33. For H₀ = 33 let A be the active support of the critical
edge union, of order a. For an individual minimal witness Q put
\(F=2|E(Q)|-8|V(Q)|\), discarding isolates. Use E for union excess
and e₀ for the induced marked excess on A. A neighbourhood is safe,
so degrees are at most thirteen. Each active position has at least
eight internal marked neighbours. Write D₀ for the sum of five minus
bare degree over A.

1. [Upper33](../upper/Upper33.md) gives e₀ ≤ 46. The [historical
   frontier](../README.md) covers 24 ≤ a ≤ 34, even e₀ ≥ 14 with
   a < 2e₀, and e₀ ≤ D₀ ≤ 5a. It splits on absence of active bare
   fives for e₀ ≤ 20 where possible. [Frontier.py](../Frontier.py)
   checks the full domain and regenerates the original 24,122 rows.
   The 551 open variants give exactly the 514 triples of
   [Open33](../Open33.csv). [Decide.py](Decide.py) checks this equality
   by key and follows the same zero-based IDs through Original,
   Original2, Original3, Original4 and Original5, with open counts
   179, 165, 141, 125 and 119 respectively. See the
   [transition ledger](../transition/RoundTwo.md) for the imported
   proofs. In particular every individual witness now spans A.
2. The [round-three parent table](../round3/Parents.csv) accounts for
   each surviving transport of those 119 IDs. The earlier Stars, Three
   and Pages plus Pair arguments dispose of 10, 15 and 2 IDs respectively.
   See [round three](../round3/README.md). The remaining 92 IDs are
   present in the zero-cut slice as well as in the full union.
   Both completed signs have 35 ≤ H ≤ 41. Excluding reduced H = 34
   would not have removed them.
3. [Order31](Order31.md) removes IDs 383–388 with a = 31,
   E = e₀ = 18 and 18 ≤ D₀ ≤ 23. It separates a tie in the starting
   selection and reprices the width in the threshold-two case.
   [Surplus](Surplus.md) removes the 78 IDs at a = 26 through 30
   with D₀−e₀ ≤ 7. It bounds the sum of selected incidences across the
   same three selections and uses them at every active deletion.
   Both tests use a single auxiliary host preserving the original
   triple. Neither transfers a normalized exterior degree to a sign.
4. This leaves IDs **114, 179, 228, 229, 277, 278, 327, 328**.
   All have e₀ = 16, a between 26 and 30, and D₀−e₀ equal to eight
   or nine. Every witness spans A, so F ≤ E ≤ e₀. [PathRank](PathRank.md)
   proves \(64a\le102F\) here, impossible already at a = 26.
   It also applies at F ≤ 18 through order 31, independently excluding
   the order-31 parents. This overlap is counted only once.

The partition in steps 3–4 covers **whole original triples**. Its
validity does not depend on sharpness of a signing price or on
sufficiency of the transport relaxation. The checker also requires
every transport of an ID to have failed before counting that ID as
excluded. [Parents5.csv](Parents5.csv) records all 514 ID decisions.

## The simultaneous comparison

[Common](Common.md) reconstructs the common active slots, original
bare incidences, signed edit counts, inactive deficits and labelled
mixed positions. [Residual](Residual.md) charges a second neighbourhood
deletion. [Completed](Completed.md) works only at the completed stages.
[Mixed](Mixed.md) handles forced edits at a unique retained exterior
vertex. [ZeroBoard](ZeroBoard.md) tests cheaper crossing reorientations
at zero retained cut.

| Test | Zero routes | Zero IDs | All routes | All IDs | Ordered X pairs over transports |
|---|---:|---:|---:|---:|---:|
| Input masks with sum condition | 42,741 | 92 | 53,860 | 92 | 58,318,087 |
| Joint test | 42,741 | 92 | 53,860 | 92 | 51,376,605 |
| Then ZeroBoard | 40,875 | 92 | 51,994 | 92 | 49,873,646 |
| Then Order31 | 40,505 | 86 | 51,620 | 86 | 49,693,072 |
| Then Surplus | 9,588 | 8 | 15,799 | 8 | 17,241,241 |
| Then PathRank | 0 | 0 | 0 | 0 | 0 |

The 11,119 positive-cut routes cover 33 IDs, all excluded. The input
pair count is the outer relation defined by both marginals and the sum
mask, not a claim of simultaneous feasibility. [Counts.csv](Counts.csv)
includes positive cuts separately and a noncumulative path-only row.
[Example.py](Example.py) checks the shared degree example at transport 1.
The missing step there would be constructing the critical graph, which
PathRank prevents.

## Transfer to H₀ = 34

[Original34](Original34.md) rebuilds the contact and weighted model
with **34 original highs**. Starting from 18,761 preliminary triples
it leaves 1,880 and proves **e₀ ≤ 44 and D₀ ≤ 47**. These bounds
hold before any promotions.

In the original 34-high host every witness has order 25 through 33.
At order 25 use the [verified 109-edge floor](../../integration/round5/Floor.md).
At orders 26–31 use PathRank, and at 32–33 use the strict density
bound of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md).
Thus every individual F is at least 18. If E ≤ 18 or e₀ ≤ 18,
a witness omitting any of the active vertices would omit at most
eight. By the [drop bound](../../active_contacts/Deletion.md) the
union excess would then be at least F + 8. Hence the witness spans
and a = 29, 30, 31 is impossible at excess 18. This argument applies
equally at the recorded reduced keys with 26 ≤ a ≤ 31.

Intersecting these conditions gives **1,588 original triples** in
[Parents34.csv](Parents34.csv). Its smallest lexicographic triple
(a,e₀,D₀) is (25,18,18). This is an open arithmetic case. The coupling
inequality (1) of Surplus also transfers with k = a−23 when the
active-deletion, coverage and crossing hypotheses there hold. Its H₀ = 33
price vectors are not applied here.

Separately, a completed graph with H = 34 qualifies in its own right
for the original 34-high bound. The reverse implication is unavailable
because completion may promote lows. On the reconciled reduced
baseline, H = 34 goes from 739 records and 3,448 record/X choices to
**398 records and 1,984 choices**. The first retained key
(H,a,E,D,e,j) is (34,25,18,30,18,1) with X from 86 to 92 inclusive.
No graph realisation is asserted. [Transfer.csv](Transfer.csv)
reports the full baseline change from 34,689 records and 422,877
choices to 28,555 and 334,615. The total includes unchanged H = 42.
No new H = 42 search or cut is used.

## Integration keys

* [Pairs5.csv.gz](Pairs5.csv.gz) contains one decision per transport
  in [Paired3](../../integration/round3/v3/Paired3.csv.gz). Match
  transport and id. Use (H,a,E,D,e,j) and (reverseH,a,E,reverseD,e,j)
  with j = 1. Preserve c,n,c₀, both signed debts, the edits and
  supportID. Mask bit k means value k. Input masks, intermediate
  joint masks and final masks are distinct. The final relation and
  masks are empty on every row. The certificate is a whole-parent
  proof. Flags for overlapping cuts remain available.
* Join jointRelation to relationID in [Relations.csv.gz](Relations.csv.gz).
  Each X row supplies the exact reverseXmask of compatible partners
  in the joint relaxation. Missing rows mean empty. Relation 0 is
  empty. [Compatibility.csv.gz](Compatibility.csv.gz) stores the
  intermediate joint, board and order-31 replay. Its last fields
  precede the remaining parent cuts. Projected z₀ and t₀ masks do
  not license a Cartesian product with that relation.
* [RecordCuts.csv](RecordCuts.csv) is a partial **record** rule for
  [Intake.py](../../integration/round5/Intake.py). Match the full six
  fields and require input_Xmask equal to retained_Xmask of
  [Records.csv.gz](../../integration/round5/Records.csv.gz). Replace
  by the indicated subset. Keep every omitted key unchanged. There
  are 6,071 PathRank cuts and 63 additional Original34 cuts.
  A failed predecessor never deletes an unrelated successor.
* Original34.csv and Parents34.csv use (H0,a,e0), with **D₀** bits.
  The latter reads retainedD0 from the former. Floor18 denotes the
  individual floor just proved. These tables are separate from
  record masks. Read decimal and 0x-prefixed integers exactly.

## Replay and trust boundary

Start from the repository root with Python 3.10+, NumPy, Bash, gzip,
GNU coreutils and g++ supporting C++17. Use a fresh process per script.

```sh
cd order67_unified_interval
bash simultaneous_selection/round5/Replay.sh
python3 -B simultaneous_selection/round5/Example.py
```

The comparison revision is
`96ac27ea986b23e75eeb0a1afb66978af37bc26c`.
The later reconciliation at
`a8771a7acce99e79ac9a86644ead35d28e379d36`
preserves both signs and supplies the full reduced masks.
[Inputs.sha256](Inputs.sha256) pins replay inputs. The script
regenerates Paired3, runs the reconciled signed audit and checks
the new proofs and result tables with assertions enabled. Temporary
builds are outside Git. Integer price verification includes the
positive residual allowances of the imported model. No optimiser,
floating-point acceptance criterion or timeout is used.

The new arguments are **unformalised**, including all transfers to
records. They depend on the original comparison floors, catalogue
checks, restoration arguments and computer-assisted bounds cited in
the proof notes and the [dependency ledger](../../integration/round4/Dependencies.md).
The replay imports those historical results. It does not rerun every
earlier graph enumeration. Prior Lean lemmas and arithmetic certificates
cover parts of those inputs only. No end-to-end Lean theorem is claimed.

## Later intake, reported separately

The [one-inactive intake](../../hall/edge110/round5/one_inactive/Intake.csv)
at `0c8d3498e20f059bcc1e5f05986b1e0ebb9a6060` concerns a = 25 only.
It has no intersection with either completed sign of these 53,860 routes.
[Overlap.py](Overlap.py) checks all 408 input masks against the same
baseline and verifies disjointness from RecordCuts. Conditional on that
stream's argument, [Overlap.csv](Overlap.csv) gives 389 records and
1,953 choices at reduced H = 34, or 28,147 records and 327,731 choices
overall. This is an optional overlay. Its graph proof is not needed for
any exclusion above. Only the intake was joined here. The advertised
standalone Verify.py was absent from that revision.

Run `python3 -B simultaneous_selection/round5/Overlap.py` from
order67_unified_interval for this additional check.
