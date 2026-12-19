# H35 · Reduced noncolourability excluded

Under the [reduced-host hypotheses](../../integration/MiddleAudit.md) and
the imported computer-assisted bounds, the H=35 slice is empty.
There is no surviving $(a,U,I,j)$ group or unresolved placement.
No new result here has been formalised in Lean.

| Domain | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| Round 17 H=35 | 173 | 21 | 579 | 3,140 |
| Removed by Path32 | 38 | 2 | 165 | 1,369 |
| Removed by simultaneous inequalities | 135 | 19 | 414 | 1,771 |
| Residual | 0 | 0 | 0 | 0 |

The two removal sets are disjoint even at the group level.
States use $(H,a,E,D)$, groups $(H,a,E)$ and records $(H,a,E,D,e,j)$.
The union has $U=4a+E/2$ edges and the induced marked graph on the
union support has $I=4a+e/2$. Neither count replaces the edge count
of an individual witness. $X$ is pure excess.

## Replay

Use Python 3.11 or 3.12 with assertions enabled, g++ with C++17
and an LF checkout. From the repository root run

```sh
python3 -B order67_unified_interval/by_high/H35/Check.py
```

The checker runs the two Round 17 scripts if present, verifies the
projection, regenerates the local checks and seed catalogue, checks
the propagated edge floors, evaluates the prices twice using integer
arithmetic, and compares all output tables. The seed build uses a
temporary directory. Add `--write` only to regenerate the three derived
tables. [Discover.py](Discover.py) is optional numerical exploration with
SciPy and NumPy. For example from this directory use
`python3 -B Discover.py 30 0 24 1364 542 84` for a candidate price.
The checker needs neither library.

The reference is Round 17 commit
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915` in the shared
Order67-40High snapshot. The live branch initially showed
`5e293561975f2316af44f4aab2c2822dc96a08ac`, its ancestor.
[After.csv.gz](../../critical_transfer/round17/After.csv.gz) has SHA-256
`306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`.
All H=35 fields in order agree exactly with the pinned
[Round 5 reduced file](../../integration/round5/update/Reduced.csv.gz).
On a checkout without Round 17 the latter is sufficient for replay.
Direct code dependencies are pinned in [Inputs.sha256](Inputs.sha256).
The [integration ledger](../../integration/round5/update/Dependencies.md)
specifies the historical graph, fixed-mask and full-placement inputs.
The proof uses only the older order floor 25 and appropriate individual
excess floors, so the order-27 upgrade to 125 edges is compatible but
unnecessary. Historical catalogue proofs, critical link classifications,
small prescribed-path checks and starting Ramsey bounds remain imported.

## Exclusion

1. [Inactive](Inactive.md) checks the joint two-low patterns on the
   same positions, including shared contacts and the mutual edge.
   There are 32 different profiles at support 30. Their marginal
   pattern tests alone do not exclude them. The common incidence
   inequalities give a contradiction in every one. Support 31 uses
   the one-low version, and support 32 has no inactive position.
2. [Path32](Path.md) gives a transferable individual bound. A
   $K_4$-free edge-minimal marked obstruction of order 32 with maximum
   degree thirteen has at least **139 edges**. The new eleven-position
   excess drop is at least 24. At twelve positions containing a centre
   with three surviving neighbours the drop is at least 22. This rules
   out every $a=32,E\le20$ placement.
3. [Eleven](Eleven.md) checks simultaneous restorations of triples.
   At a pure eleven with eight zeros, four marked anchors, eighteen
   marked incidences and sixteen conflict payments are necessary.
4. [Proof](Proof.md) couples these counts to both comparisons on the
   same positive positions. Each price makes the upper bound for
   the number of internal bare edges of that class strictly negative.
   All 18 prices start with the universal cap 84. Their magnitudes
   depend on scaling and have no extremal interpretation.

| Certificates | Domain after Path32 | Placement/X choices |
|---|---|---:|
| P01–02 | $a=30$, split by mixed count | 319 |
| P03–05 | $a=31$, split by mixed count and $E=34$ | 1,964 |
| P06–07 | $a=32$, one mixed high | 452 |
| P08–12 | $a=32$, no mixed high, $E\ge28$ | 273 |
| P13 | $a=32$, no mixed high, $E\le26$, $e\ge24$ | 665 |
| P14–18 | $a=32$, no mixed high, $E=e=22$, split by width cap | 93 |
| Path32 | $a=32,E\le20$ | 2,401 |

In particular, the three records at $a=31,j=2$ have $U=I=141$.
P05 covers $D=39,40,41$ with respective $X$ sets
$\{88,89\},\{89\},\{88\}$. The three $a=32,j=4$ records
have $(U,I,D)=(151,151,46),(151,151,47),(152,152,48)$ with
$X=81$–$84$, $82$–$83$ and $82$ respectively. P12 covers all three.

## Transfer files and boundary

[Removed.csv](Removed.csv) lists each six-field key, decimal removed
mask and certificate ID. Intersect masks with the current catalogue
before removal. Leave keys outside this domain unchanged.
[Residual.csv](Residual.csv) retains the original schema with no data
rows. Bit $X$ denotes $X$ itself. Extrema use the first and last set
bits. The historical near field uses positions $X-67$ through $X=80$.

`AllPlacements` means that every full placement for a bit is contradicted.
[Ledger.csv.gz](Ledger.csv.gz) lists the supporting certificate per
placement, with masks grouped by certificate and integer bound.
The auxiliary columns are marked cut, active slack, mixed count,
inactive marked sum, mixed counts by marked degree and marked edge counts
between the three positive classes. The chain field records Path32 or
a price ID and its upper bound on $B$. Use only the full refinements
$S\ge0$. The rows with $S=-1$ are partial tests already intersected in
the [input](../../integration/round5/update/Refinements.csv.gz).
The checker covers 1,491 placements and 6,167 placement/X choices.
Different placements can support the same bit. Within a placement
the ledger masks are disjoint. At record level every bit occurs in
exactly one of removed and retained.

If the earlier endpoint exclusions are accepted, this advances the
reduced lower bound to **36**. There is a separate audit caution in
[the positive-start argument](Proof.md). A retained witness of a
collision can be reached by a bare spoke. This proof budgets $hR$
and does not rely on the smaller reimbursement in the older H=34
refinement. That older argument deserves a separate check. The H=35
input uses the distinct Next/System calculation. Signing and completion
can raise the high count, so no exclusion of original $H_0=35$ follows.
The individual Path32 bound applies in either host under its own hypotheses.
