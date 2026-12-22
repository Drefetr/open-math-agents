# Original H₀ = 33 with 31 active lows

Under the noncolourable original-branch hypotheses and computer-assisted
inputs of [Three](../round3/Three.md) and [Layer](../transition/Layer.md),
**a ≤ 30**. The six remaining parents at a = 31 have induced excess
e₀ = 18 and D₀ = 18 through 23. We exclude all six before either signed
completion. In [Paired3](../../integration/round3/v3/Paired3.csv.gz) this
covers 374 transports, 370 with c = 0. All six IDs occur at zero cut.

## A single auxiliary host

Apply the moves of [Normal](../transition/Normal.md) and the extra
three-neighbour move of Three until stable, then complete among highs.
Both moves shrink the marked graph while preserving the low-induced
graph with its labels, every low bare degree and the high set. Every
minimal witness on the active support persists. No new minimal witness
appears. The completion adds only bare edges. By the imported proofs this
host is still K₄-free with no safe fourteen. Thus it has the original
(a,e₀,D₀), even though other parameters can change. All following rows,
including both uses of width, concern **one such host**.

Use the Layer model with its [Restart](../transition/Restart.md) inputs
and the Normal vertex restrictions. In particular every active deletion
admits a good colouring, since all minimal witnesses span A here. Write
d,b,h = d−b for ambient, bare and marked degrees, and j for marked
degree into A. Then the number m of marked crossings satisfies

    m + Σ_{x in A}(13−d_x) = D₀−e₀ ≤ 5.

The model uses induced e₀ throughout this identity. No substitution of
a witness excess for induced excess is needed. The width W = Σ(d+b)
is even by handshaking. [Layer.csv](../transition/Layer.csv) gives W ≤ 1374
for the six triples and W ≤ 1366 for the last.

## Keep the tie at seven on the zero side

For each of the 33 highs put q = h−j and
Q(q) = (0,0,0,0,2,2,3,4)[q]. In the deduction from Layer's base score
the sum of the seven largest Q values is

    min_{λ in {0,2,3,4}} (7λ + Σ_high max(0,Q−λ)).

Indeed taking λ at the seventh value gives equality, and any λ gives
an upper bound by summing over those seven terms. Layer already accounts
for the extra unit saved at degree seven. Only a minimizing threshold is
needed. This distinction matters for upper certificates.

* With at most seven highs of q ≥ 4, λ = 0 works, including equality
  at seven. Start with **all** such highs and the three inactive lows I.
  Four colours still suffice by the order-ten check in
  [Lower32](../../../order67_lower33/Order67Lower32/Order67Lower32.md).
  All remaining high insertions have exterior marked degree at most three.
* Otherwise a minimizing threshold belongs to {2,3,4}, and at least
  eight highs have q ≥ 4. Add this last inequality as row `q4` to
  every positive-threshold model. Its vertex coefficient is independent
  of the marked degree s toward I, so the old interpolation is exact.

On the zero side, split on bipartiteness of the type O conflict graph
in [CrossCoverage](../../../order67_lower33/CrossCoverage.md). In the
bipartite case reuse the two choices of Three and the separate
[Simultaneous](../round3/Simultaneous.md) rows for e₀ = 18 as implemented
in [Cycle](../round3/Cycle.md). The proof there allows six crossings.
Keep its local column filters and tighten the aggregate upper bound to
five. The only use of the earlier six-high limit was that I and all
highs of q ≥ 4 admit the four-colour start. The same start exists at
seven. In particular all postponed highs in Three have q ≤ 3.
The priced comparisons may choose different selections on the same host.

If type O is nonbipartite it contains a five-cycle on the crossings of
a single active vertex. This needs D₀ = 23 and m = 5. Apply the cycle
case of Cycle with zero additional crossings. Its allowance of one
extra crossing and degree slack up to one is a relaxation. Here too
the starter on at most ten vertices has the required covering triple.
The five-cycle column of the output is blank exactly where the cycle
is impossible by the crossing count.

## A second width bound under threshold two

The two larger thresholds are strictly excluded already at W ≤ 1374.
At threshold two keep the complete score inequality of Layer as a row
`allow`, use `q4`, and upper-bound 100W−136000. The largest corrected
numerator over the six cuts is 9,472,934,336 at scale 10⁸. Thus
100W−136000 < 200. Evenness gives W ≤ 1360. Regenerate the grouped root
inequalities at this smaller cap, still at threshold two. The largest
corrected score numerator is −4,631,532,905. This proves the required
strict exclusion in the last alternative. We never apply this smaller
cap to either signed successor or any other threshold.

## Exact replay and transfer

Run from `order67_unified_interval` with assertions enabled and g++
available.

```sh
python3 -B simultaneous_selection/round5/Order31.py
```

The script checks [Order31.json](Order31.json) on regenerated columns
and compares the resulting [Order31.csv](Order31.csv) byte for byte as
text. Column names identify the price vectors. In `width` the required
upper bound is strictly below 200·10⁸. Every other applicable column
must be negative. [Residual.compute](../upper/Residual.py) checks signs
on inequality prices, uses integer coefficients, and adds every positive
column residual times the mass cap of its family before testing each
cut. Equivalently add the priced nonnegative row slacks to the objective,
choose the specified cut once and bound all other contributions by those
family maxima. Numerical search supplied candidate prices only. No
solver or floating-point tolerance enters verification.

Join on `(id,a,e0,D0)` in [Original5](../transition/Original5.csv) and
remove every transport of each excluded parent regardless of E, either
successor key, X masks or the placement of edited vertices. This rule
makes no claim about the same successor reached from another ID. The
result is conditional on the project inputs and prior finite checks
cited above. These new deductions have no Lean formalization.

The comparison revision is
`96ac27ea986b23e75eeb0a1afb66978af37bc26c`. The hashes of Original5.csv
and Layer.csv appear in [the round-three manifest](../round3/Inputs.sha256).
Additional direct dependencies are pinned below.

```text
3398cd67fb4875ab5defc9659258fe9ff03bd1b60e88e3ff7ee3a0dbccf965f9  simultaneous_selection/transition/Layer.py
15eaed80f33c3d699efcfca9cd6ce1be3a59804b4bb84d3e8d47cabb15a821f4  simultaneous_selection/transition/Normal.py
b80e3ea4fadfc180ccc3a6fb1ccd9f0bcf40afe94a849caab225499a09351ca4  simultaneous_selection/transition/Restart.py
ac362fb92050fe5065f462a7ba65128c5e8f99f1ea5344659cd4de2da9248f5c  simultaneous_selection/transition/Universal.csv
f665dc50be64a57e7bd35dc72707c4aea82f6c425a2d653aa3dbce0b83b6aefe  simultaneous_selection/round3/Three.py
be980d6eaf75f76143813d29dc08c4bd7d1634c2e5928e204a7cb1d5e87bc4d7  simultaneous_selection/round3/Simultaneous.py
e72afa5d8241c0d6618266019a23085f13b78a8632e75bb70a4351128f189cd4  simultaneous_selection/round3/Cycle.py
b5218daa39057015eadc18c6fabececcf99582b609decc3612110ef2ac88a370  simultaneous_selection/upper/Residual.py
```
