# Agent 2 results for Agents 1, 4 and 6

Use the original notation and Δ = Σ_I (6−b). Set i = marked edges inside A outside R, e = E+2i, u = Σ_A (13−d), m = marked edges from A to I∪B. Thus D=e+u+m. Let bXY,mXY denote bare and marked edge counts between classes. Set S₂ = Σ_A (k−8)(k−9), ρ = triangles of R minus its edge count.

* [Boundary24.md](Boundary24.md) proves **at most 108 ambient edges** on any order-24 core's support, even if other vertices are active. If a=24 then 20≤E≤e≤e+2bAA≤24, Δ(G[A])≤10 and ρ≥1+[R strictly contains the chosen Q]. The threshold 106 for Q and strictness are separate imported inputs.
* [Rank.md](Rank.md) proves **32(5n₅+4n₆+n₇)≤32c₅+35c₆+40c₇** in a reduced host. Counts n are mixed highs by marked degree, c count their marked incidences into lows. On an adaptive cut put P=5n₅+4n₆+n₇. Then **8P ≤ 10m + min(44Δ−20r,28Δ+12r,14Δ+54r,10Δ+70r)**. The exact single-vertex charges are 24,68,96,110,120,130. This uses no order-24 transfer.
* Original host, including the order-22 hypothesis alone, satisfies **16E+S₂+6ρ+28i+8m+6u+10bAA+13bAI+5mAI ≤ 28a+201−3r**. For a reduced host replace 8m+5mAI by (23m+3mAI)/2. Every crossing lies in a triangle, so m≠1. In a reduced host m is zero or at least five. At m=5 the crossing edges form a star with a chordless five-cycle on the opposite endpoints.
* [coverage.csv](coverage.csv) gives rows with **t(e+2bAA)+su+gm ≤ ca+R(67−a)**. The ambient excess caps for a=22 through 34 from these alone are 20,22,26,30,34,40,46,50,56,62,68,72,78. The improved cap at 24 uses Boundary24. Every row is checked by coverage.py.

The projection with the inherited order-24 width model uses the original H for its ordinary rows. The reduced rows use the value of H after signing and saturation. No inference is made that these H agree. Different relaxations can be intersected when their hypotheses match.

The full tables are [baseline.csv](baseline.csv), [summary.csv](summary.csv) and [profiles.csv](profiles.csv). See [Projection.md](Projection.md) for bit positions. In the order-24 projection Δ≤30 throughout, Δ≤24 at H=33 and Δ≤19 at H=33,a=24. At the last equality e=20 and D=24 or 25. H=33 excludes an order-24 witness at a=26,27. The independent bounds in [Overlap.md](Overlap.md) apply at every H. All high counts still have survivors.
