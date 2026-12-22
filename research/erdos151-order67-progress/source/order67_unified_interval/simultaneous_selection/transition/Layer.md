# Repricing all single active deletions

Assume the original 33-high, noncolourable case and the inputs of
[Restart](Restart.md), [Early25](Early25.md) and [Last25](Last25.md).
Combine those with [No14](No14.md) to get a≥26, 16≤E≤e≤22 and
colourability after **every** active deletion. Work with the original
host completed only among highs.

Of the 291 triples left after those tests and [Incidence25](Incidence25.md),
the layer checks remove 110. In particular

* D−e≤9. Debt eight or nine requires e=16 and hence E=16.
* At debt nine the only possible a are 28,29,30,31.
* At e=22 one needs a≥31.

The profile table includes overlaps with older exclusions. The final
disjoint attribution is in [Original.csv](Original.csv).

## Simultaneous choices

First maximize 100W on the two regimes of Restart, with the weighted
objective imposed as a constraint. Use no starter improvement here.
Round down separately to even W for every cut. The resulting integer
cap permits all grouped root inequalities in Restart with any U at
least this cap.

For the second pass keep the legacy score in both regimes, and use
the exterior triple when D−e≤7. In the latter apply Restart with
Q replaced by (0,0,0,0,2,2,3,4) **for the deduction only**. Keep the
old balanced penalties and old Q in the base score. This works as
follows. Deduct 102 per seven, then deduct 102 times the top a−24
modified values using the four thresholds 0,2,3,4. Seed the chosen
highs together with the inactive lows. A seeded seven gets the same
total saving 510. For unseeded sevens the uniform random remaining
order gives the 102 improvement by [Early25](Early25.md). Inserting
a seven with an uninserted neighbour only needs the ordinary covering
extension through six. A seven with seven earlier neighbours can
drop coverage on its own spokes.

When D<a there exists an active bare five. Take that deletion in
the triple. It loses width 36 and the constant is 546, irrespective
of any larger old deletion allowance. It has no marked crossings.
Every exterior chord in a crossing triangle is covered because each
of its high endpoints has exterior marked degree at most six.
Use [CrossCoverage](../../../order67_lower33/CrossCoverage.md) for zero
crossing surcharge here. In the other cases keep the old allowance.

The weighted calculation at larger debt uses no such extension. In
both regimes apply the split into exact marked incidences s towards
inactive lows as in Incidence25. The pure, mixed and reverse rows
are those of [Sixteen](Sixteen.md) and Early25 with 25 replaced by
a lower bound A on a and the inactive capacity by 34−A. Thus the
former demands can only weaken. All entries involving s are affine,
so the two end columns suffice. Use the bip and lb1 estimates of
Last25. For the latter use P≤34, where P counts active bare fives.
Writing L for the bonus left side and B for the bare-neighbour
supplement there gives

    64(L−684) ≥ ⌊64·76/34⌋P + Σ B(x).

Indeed if P is positive then L≥760+max B(x), and the supplements
are nonnegative. When P=0 use the ordinary bonus inequality.

## Two summed comparison rows before signing

Apply the singleton proofs of [Weighted](../../active_contacts/Weighted.md)
and [Exterior](../../active_contacts/Exterior.md) with E₀=16. Only
vertices with actual h=0 get the pure charge. No signed-host rank
estimate, peeling rule or minimum degree six is assumed. Here are
the details needed for that transfer.

At a pure vertex of bare degree b and p>0 neighbours in A put n=a−p.
For each active outsider count bare contacts to its independent
neighbourhood. The sum of deficits from two, truncated below at
zero, is at most β. Use β=2n through nine. For b≥10 use the minimum of

    195−14b,   n+z,   (14−b)b+2z,      z=(17,8,3,0).

The first follows from the basic raw contact floor 24b−126, allowing
two per outsider elsewhere. For the others there are at most z zeros
by the K₄-free Ramsey bounds on vertices extending the neighbourhood,
and at most 14−b private users per position by replacement. These
are the elementary inputs in [Families](../../pure_neighbourhoods/Families.md).
Hence at least max(0,2n−β) bare incidences go into this neighbourhood
from active outsiders. The internal critical edges from the p neighbours
go entirely to the outsiders. Together with the active width deficits
they supply 16+8p as in Weighted. The doubled payment is therefore

    2[(2(T₁₂(66−b)−T₁₂(65−b))−18)n+16+8p+2 max(0,2n−β)].

This payment is subtracted separately from each row, never twice
in one row. With p=0 or h positive use zero. At a surviving vertex
the full row uses the paired minimum F. The exterior row uses cst
in Layer.py, ordering the two residual degrees l≤r and assigning as
many exterior marked incidences as possible to l. The three deletion
multiplicities are the number of active nonneighbours, bare active
neighbours and marked active neighbours. For an order interval the
checker may use the maximum of each coefficient over all its orders.
Every choice gives a necessary inequality on the same original graph.

## Independent arithmetic

Run `python3 -B Layer.py` with g++ and assertions enabled. Layer.json
contains integral prices. W-prefixed names are width prices. Remaining
names encode debt regime, U, lower and upper active order, lower and
upper induced excess, specialized order (0 permits the whole interval)
and threshold (−1 for the legacy regime). The first letter of these
names has no mathematical significance. The checker uses a price only
on cuts in its domain with certified W≤U. It checks the four starter
alternatives separately. Within each take the minimum valid corrected
numerator, then take their maximum. A missing alternative leaves the
cut open. Each numerator includes every positive family rounding
allowance at scale 10⁸. The largest negative final numerator is
−810,932,744. No optimizer is used in replay.
