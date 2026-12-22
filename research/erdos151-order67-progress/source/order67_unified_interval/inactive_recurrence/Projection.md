# Exact projection of the deletion and incidence bounds

The fine table assumes [critical order at least 24](../critical_transfer/README.md). Use the inherited comparison and link inputs in [Order67Lower30](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md), sections 1–4, and the stronger deletion table from [Upper32](../../order67_lower33/Upper32.md). This projection does not apply the exclusions proved there at any other H.

## Why these rows transfer

Complete **only among existing highs**, adding bare edges with no common neighbour until no such pair remains. This preserves the low vertices, all their incidences, the marked graph and H. An obstruction remains an obstruction. Every low quantity reported here refers equally to the original graph. For the separate reduced table the graph already has diameter at most two.

The common comparison model uses 67 positions, safe cap 13, contact floors, the critical link conditions, edge and unit incidences, private groups and the weighted deletion estimate. Its high and low totals are set to $H,67-H$. In particular the contact rows between A and I use $4ar$, and its internal inactive edge cap uses $r^2/3$. The input to the dense row at an active vertex with j marked neighbours in A is $10[j\ge9]-2$. This is the inherited eight-link incidence bound. The initial weighted inequality is

$$
87W'-3\sum_v\theta(b_v)+3L(a,e,D)\ge87\cdot1336 .
$$

Here $W'$ is the adjusted sum of $d+b$ with the star and leaf deductions of Order67Lower30, and $\theta$ is zero through nine and then 6,16,30,44. The loss table uses only order and internal excess of the live support and its bare debt, with the fixed host and comparison constants. Every later nonempty live support is a union of original witnesses, hence still has order at least 24. Its order is at most 34, inside UpperFloor's limit 35. Strict $2e>a$ applies by section 2 there and the eight-edge witness cut, also with E in place of e since those same witness edges lie in R. The initial e is even, at least 14 and at most 78 by [coverage](Coverage.md). It cannot increase under a live deletion since all lost active vertices have internal degree at least eight. The range fits the table's excess limit 102. The improved lost-set checks are local and `U.check_links()` rechecks the eight-link bounds and the 56 numerical cases.

In [projection.py](projection.py) `V.system(H,14,78,24,34)` builds these common columns. The assignment to `CASES` passes the high-count whitelist. The initial width is 78 to avoid special rows for small excess. The replacement of `deletion_table` uses the verified UpperFloor digest. No additional H=31 or H=32 averaging or selection rows are enabled. The bound for the active marked excess e uses only **internal** marked degree, without a cap of 78 on total marked excess including the cut. The prior graph lemmas and their catalogues remain dependencies. The replays here verify the projections, not the entire upstream proof.

## Certificate convention

A column v has integer score $s_v$ and coefficient vector $c_v$. Nonnegative integer multiplicities n from a host satisfy $\sum n_v c_v\ge b$ with equality on the designated equality rows. The only nonzero right sides are H, $67-H$ and 1. Its score is at least $T=87\cdot1336$. Each vector in [prices.json](prices.json) has a nonnegative integer score multiplier w under `weighted` and row multipliers p, free on equalities and nonnegative elsewhere. Missing entries are zero. The verifier checks all signs and names. Such a host necessarily has

$$
-wT-p\cdot b+\sum_v n_v(w s_v+p\cdot c_v)\ge0.
$$

The multipliers were found by numerical optimisation. Their discovery or optimality has no role in verification. All column arithmetic is in Python integers. For each family other than vertices and cuts, replace its contribution by the maximum of zero and all its column values, times the upstream bound on total multiplicity. These bounds are 435 each for bare and marked edges, 10452 for units, 35912 for slack, 67 for repair and 175071 for receive. Denote the resulting constant including $-wT-p\cdot b$ by C.

For a high use the maximum vertex price B. For a low outside A let $I(d)$ be the maximum price at fixed defect $d=6-b$. For an active vertex let $P(x,y)$ be the maximum at $x=j-8$, $y=5-b$. On the reduced branch restrict vertices to total degree at least six and marked degree either zero or at least five. Start both convolutions with a zero value at the origin and $-\infty$ elsewhere.

$$
\begin{aligned}
F(r+1,\Delta)&=\max_{1\le d\le6}(F(r,\Delta-d)+I(d)),\\
J(a+1,e,D)&=\max_{0\le x\le y\le5}(J(a,e-x,D-y)+P(x,y)).
\end{aligned}
$$

Each additional inactive position therefore changes the exterior score at fixed a by convolution with $I(d)-B$ when H decreases by one **for fixed column prices and domains**. The constant and high-dependent columns must be re-evaluated at the new H. For each cut column of price z compatible with $(a,e,D)$ retain only

$$C+HB+F(r,\Delta)+J(a,e,D)+z\ge0.$$

Take a union over compatible cuts and intersect across all price vectors. Relaxations for different multipliers can use different maximising vertices. Apply the local filters in [Contacts.md](Contacts.md) and the crossing-size conditions in the README. No simultaneous graph realisability follows.

## Reading the tables

* [baseline.csv](baseline.csv) uses order 22, $E\ge8$, $E\le Z$, the three contact planes with nonnegative costs dropped, the private-group prices and $r\le\Delta\le6r$. For each even E and Z it maximises u from coverage with m dropped, giving a lower bound on K. The interval $K\le5a-8$ uses the same weak hypotheses.
* [profiles.csv](profiles.csv) uses order 24, strict density, the 106-edge input at a=24, the ambient 108 cap there, the priced columns and the local filters. Each row encodes fixed `reduced,H,r,a,e,D`. Bit j of `defect_mask` means $\Delta=r+j$ survives. Bit u of `slack_mask` means that u survives, with $m=D-e-u$. Their Cartesian product is the stated relaxation. K extrema range over the slack choices and internal bare counts. For a particular u use `local.support` for the interval and retain the parity $K\equiv5a-e-u\pmod2$.
* [summary.csv](summary.csv) groups by mode, H, r, a. `pairs` counts $(e,D)$ and `tuples` counts $(e,D,\Delta,u)$. `joint_max` bounds $D+\Delta$ and `bI_min` bounds $\sum_I b$ below. AB counts all active-to-high edges. Its lower bound uses both direct coverage on B and $K-13r$. Its upper bound uses K. Each extremum is separate.
* `reduced=0` imposes no signing hypothesis. `reduced=1` uses H **in the reduced host**. Neither table requires the same H in both hosts. The detailed rank inequalities in Rank.md, the overlap test and the separate simultaneous selection exclusions are additional constraints for a more detailed search. The files deliberately do not assume them all at once.

The second implementation in [audit.py](audit.py) independently enumerates inactive multisets and computes the active recurrence on dense signed 64-bit arrays. It checks a strict absolute bound below $2^{61}$ before doing any additions, masks unreachable cells and compares each complete table. [tables.py](tables.py) separately scans internal bare counts, checks slack masks and K extrema, and regenerates the summaries. The default replay compares bytes without editing the tracked tables.
