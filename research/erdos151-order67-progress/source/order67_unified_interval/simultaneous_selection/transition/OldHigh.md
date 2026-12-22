# Signed pure excess on the original highs

For **every** minimum-positive signing before diameter completion,
the signed pure excess on the original 33 highs satisfies
\[
 Y=\sum_{v\in H_0}(b(v)-9)_+\ge Y_a.
\]
Thus at least 65 units of excess occur on original highs, even when
the signed host has many promotions. This concerns the signed degrees
and Universal.md gives the separate bound on original degrees.
At least **twelve original vertices with b₀≥8 have signed b≥11**.
All these vertices are now pure.

| Signed boundary m | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 |66|65|66|67|68|69|71|72|74|75|77|
| 5–10 |67|66|68|69|70|71|72|73|76|77|78|
| ≥11 | — |65|67|68|69|71|72|73|76|77|78|

Use the hypotheses and notation of ZeroBoundary.md, which gives
the first row. Each column is indexed by active order a.

At 5≤m≤10 there are at most 1+[m≥9] exterior mixed vertices by
SmallCut.md. At each such vertex with n incident negative edits
we have 29w−P(w)+48n≤598. This pays for the exceptional pure
incidences of Universal.md charged to that vertex. Charge only
exceptions among original inactive lows. At the active end at most
t=min(D−e−m,D₀−e₀−m) charges are needed. For the original lows
use the baseline 574, and for original highs either of the affine
bounds 526+48(b−9)₊ or 534+44(b−9)₊. Each mixed exterior vertex
therefore needs at most 72 additional units. With L as in Universal.md,
\[
 \min(48(Y-66),44(Y-66))\ge
 29\cdot1336-L+29(2D-e-m)-48t-522a-622\cdot33-574(34-a)
 -72(1+[m\ge9]).
\]
Enumerating the same ranges gives the second row.

At m≥11 use the 8,011 columns of Canonical.py with three additional
coordinates. The first is −(p+n) at active vertices, zero elsewhere.
Its sum is −(e₀−e)−(m₀−m)≥−(D₀−E−11). For the other two, count n
and p respectively at mixed vertices and subtract one on each pure
vertex with b=11 and b₀≤7. Their sums are nonnegative by the
retained-chord argument of Canonical.md. Price the objective
[b₀≥6](b−9)₊, using a zero price for the signed high count. The
original high count is still 33. Apply the price at every possible
a,E,D,D₀ from Open33.csv after No14.md with D−E and D₀−e₀ both
at least eleven. No such row has a=24.

## Joint threshold counts

For i=11,12,13 let Jᵢ count vertices with **both** b₀≥8 and signed
b≥i. Put J=J₁₁, use B from Universal.md and define the refund
\[
 R=\sum_{v\in O\, :\, h=0,\, b\le9}(574-\psi(b)).
\]
In every boundary case,
\[
 136J\ge 48J+44J_{12}+44J_{13}-R
 \ge 48\cdot33+c_a+\max(0,24m-44)+B.
\]

Indeed, change the exterior baseline in Universal.md to 574 at every
vertex. A pure vertex at ten exactly meets it. The increments at
eleven, twelve and thirteen are 48, 92 and 136. A pure vertex omitted
from J despite reaching eleven must have b=11, p≥4 and n=2, so it
pays for its 48 by the same retained-chord argument. These payments
still use distinct negative incidences. The mixed estimate with this
baseline is
\[
 29w-P(w)+48n-574+[h=5]+21(h-6)_+
 \le -5(h-g-5[g=5]).
\]
It holds pointwise and the peeling sum is unchanged. The lower bound
now uses −574(67−a) in place of −622·33−574(34−a) in Universal.md,
which adds 48·33. The first inequality uses J₁₃≤J₁₂≤J and R≥0.
In increasing a from 24 through 34 the lower bounds on J are
12, 12, 12, 12, 13, 13, 13, 14, 15, 15, 15.

Run `python3 -B OldHigh.py` to verify the two new Y rows and the
joint counts. The large-cut price has scale 10⁷, is embedded in
the checker and uses zero-based indices of the Canonical columns
followed by the three indicated rows. The joint calculation uses only
the explicit integer charges above.

## Eighteen original highs reach ten

Let P count original highs with signed b≥10. For m≤10 use 522+188[b≥10]
on the original pure highs and 574 on the original inactive lows.
Keep the same charge for low exceptions. A mixed vertex now needs at
most 76 extra units. For c=1[m>0]+1[m≥9] the resulting bound is
\[
 188P\ge 29\cdot1336-L+29(2D-e-m)-48t-522a-522\cdot33-574(34-a)-76c.
\]
The checker verifies that this exceeds 188·17, including m=0 with
its stronger bound on t. For m≥11 intersect the original triples
with Incidence25.csv, verified by Incidence25.py. Only six triples
with D₀−e₀≥11 remain, all at a≥30, so 4P≥Y≥71. Thus **P≥18** in
every case. The Y, P and J lower bounds persist on completing the
diameter after the chosen minimum signing, since b never decreases.
