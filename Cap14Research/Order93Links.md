# A stronger link test for support orders 23 and 24

[General93Floor.lean](../General93Floor.lean) proves
`Order27.floor24_of_cap15_from_93`. In a K₄-free host of order at least
93 with `graphCap G 15`, every minimal marked witness has at least
24 supported vertices. This strengthens the earlier floor of 23.
The [initial profiles](Order93.md) are useful for comparison. The proof
does not assume those enumerations. The section on support order 24
below remains research only.

Run `python -B ReplayWitness93Links.py` from the repository root.
The [script](../ReplayWitness93Links.py) uses the original link matrices
and floor rows without altering them. All its tests are necessary
conditions. It never assumes a globally consistent realization of a
set of local labels.

Use the same notation as in [Order93.md](Order93.md). In particular
$e$ counts unordered witness edges, $E=2e-8q$, and $L,N,T,B$ are
the counts at degrees 8, 9, 10 and 11. All light and heavy positions
are defined by degrees in the witness.

## An eleven loses one unit of link load

For an eleven let $z$ be its exterior pool size, $p_i$ the eleven
bare private group sizes and $P=\sum_i\max(3,p_i)$.
Equality in the old load ceiling (6 at 23 or 8 at 24) would require
$2z+P\ge69$ by the doubled exterior inequality. Each $p_i\le5$,
so $7\le z\le13$. The sum of
[group_cost](../WitnessOrder/SlackOne.lean) at $(4,z,p_i)$ is at most
$4z-2\,\mathrm{core}_4(z)$ by
[Family.total](../WitnessOrder/Charge.lean) and
[small_charge_seven](../WitnessOrder/Small.lean). Maximising credit
over those integer choices gives the following upper bounds.

| $z$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $P$ | 55 | 52 | 49 | 46 | 40 | 35 | 33 |

Only $z=7$ with all groups full could work. Every pool vertex must
meet each group, since `Family.avoiders` gives safe-set cap zero
on the avoiders. Each group must then receive at least $7+(7-5)=9$
incidences from the pool by `Family.full` and the definition of
`charge`. The pool also has internal ordered mass at least six.
Its ambient degree sum therefore reaches $6+11\cdot9=105=7\cdot15$.
Every pool vertex has degree 15 and all its neighbours are in the
pool or the groups. These sets are disjoint subsets of the exterior.
The root meets no group vertex, since it would complete a triangle on
the bare edge to that group's anchor. It also meets no pool vertex by
the exhausted degrees. This leaves a degree-15 non-neighbour with no
common neighbour, contradicting
[full_meets](../GeneralCap14Pool.lean). The new ceilings are 5 and 7.
[General93Top.lean](../General93Top.lean) proves the first ceiling as
`eleven_cap93` using `prices94` for the nonexceptional pool sizes.
The second ceiling is part of the research calculation.

## Removing elevens at support order 23

An eleven-link $H$ has at least six lights since its load is at most
five. Its witness has at most 107 edges. Every loss misses every light.
Seven missing positions cost at least $120+22+14\cdot7-24=216>214$,
by `bill_of_missing` on those seven and Mantel. A loss must therefore
miss exactly six lights and leave five nines. The nines have zero
exits by `Stable.pay`. Selecting a nine must retain the centre since
a loss would miss at least seven positions. But the resulting firm
ten-link would have a zero cut of four against six. This contradicts
[Firm.exit_bound](../WitnessOrder/Cuts.lean). Thus all selections retain.

By `eleven_heavy` and `eleven_light` the link has exactly six lights
and five heavies, with a matching among the lights. Count a heavy–light
edge with weight one plus the light's internal light-degree. Each light
gets at least two by `two_link`. Each heavy pays at most two. Selecting
it drops itself and all adjacent lights, including any partners via
[Kept.spread](../WitnessOrder/Drop.lean). Only three positions may drop
and a heavy cannot meet both ends of a pair in the triangle-free link.
This would require $12\le10$. Therefore $B=0$.

It follows that $T=E-23+L$, so $11E+3T\le345$ and parity give
$E\le28$ and $e\le106$.

## Local inequalities at 23

Use the checked [eight- and nine-link catalogue](../order67_lean/master/SmallCensus.lean)
and [ten-link catalogue](../order67_lean/master/SmallCensusTen.lean).
The matrices in the latter are read from $100$-bit blocks of
[tenAtlas](../order67_lean/master/SmallCensusTenData.lean), whose
equality with the ordered catalogue is kernel checked. The numbering
uses the same minimality, K₄-freeness and two-triangle conditions as
in the earlier link arguments. No cap-13 host assumption is involved.

Label each link by degrees 8, 9 and 10. For the root degree $d$, let
$l,n,t$ count those labels and $u$ be the unordered link edge count.
Write $lt,nt,tt$ for edge counts between the indicated classes,
counting an internal ten edge once. Require the following tests.

* $n+2t$ is at most 15, 13 or 10 for $d=8,9,10$, with ceiling nine
  at a ten touching another ten. At an eight, each light has at most
  one light neighbour in the link by the diamond restriction used in
  [EightLoad](../WitnessOrder/EightLoad.lean).
* For each selected position there must be a retained or a lost
  outcome. In the retained case close the deletion of the selection
  under adjacency to lights. The complement must have at least eight
  vertices and be firm, since it contains the retained link. Firmness
  forbids a two-colouring with at most one monochromatic edge.
  The script needs at most two positions in the closure. Once a third
  drops even a ten cannot retain eight.
* For a loss test all missing sets $Z$ containing the selection and
  all lights. A surviving nine has no exits into $Z$, a surviving ten
  at most one. The half-bill from [Lost](../WitnessOrder/Drop.lean) is
  $$60+d+8|Z|-l+|Z\cap T_H|-e(Z)\le106,$$
  where $T_H$ is the set of tens in the link. This uses the actual
  load $|Z|-l+|Z\cap T_H|$. Different selections can use different
  outcomes.

| Root | Matrices | Accepted labellings | Inequality | Largest left minus right |
|---|---:|---:|---|---:|
| 8 | 7 | 480 | $2u+54\le2nt+30tt$ | 0 |
| 9 | 61 | 116 | $2u+2lt\le12+4t$ | 0 |
| 10 | 882 | 76 | $2u+4n+15lt\le80$ | 0 |

### Kernel certificate

[General93Masks.lean](../General93Masks.lean) encodes the two outcomes.
[General93Check.lean](../General93Check.lean) proves `verify_valid`.
For a retained centre it suffices to test firmness after deleting
the selected position alone. The retained link is a subset of this
larger link. The checker still propagates the forced light deletions
twice for the size bound. It can ignore the diamond test. The second
Python replay uses these weaker tests and accepts 480, 116 and 130
labellings respectively, with largest differences zero in all three
classes. Counts are cross-checks, never inputs to the proof.

A hint $(i,c)$ gives a candidate two-colouring after deleting position
$i$. The checker recomputes both monochromatic edge counts from the
matrix. Only an accepted hint can force a loss. One such loss restricts
the light mask. For each position where retention fails, the checker
takes the union over permissible losses of the words of eligible ten
masks, then intersects these unions across the positions. Bit $t$ in a
word means that the ten mask $t$ is allowed. A loss requires all
surviving positions incident to it to be tens, and limits the number
of tens inside it by the bill. The proof shows the real masks survive
each filter. Dropping hints can only increase the search.

[General93Data.lean](../General93Data.lean) checks all cases directly
against `Small.cases89` and `Ten.cases10` by `decide +kernel`.
[General93Row.lean](../General93Row.lean) transports actual witness
outcomes to the masks and the inequalities back to the witness.
Internal edge mass counts both orientations, so the ten–ten
coefficient on ordered mass is 15.

### Summation

Sum over the actual support. Terms for nine–ten edges cancel in the
two orientations. A triangle of types 8,9,10 gives one $nt$ at an
eight and one $lt$ at a nine. A triangle of types 8,10,10 gives one
$tt$ at an eight and two $lt$ at tens. Subtract three times the
degree at every vertex to obtain
$$
 0\le 6(\#\text{triangles of }Q-e)=\sum_x(2u_x-3d_x)
 \le 50T-78L-15N .
$$
The lower bound is the incident triangle rank on **the witness**
at the full vertex set, before passing to host triangles in
[witness_triangle_rank](../GeneralCap14ActiveRank.lean).
Consequently $1794=78\cdot23\le63N+128T=64E-N\le1792$.
[General93Sum.lean](../General93Sum.lean) proves the contradiction
in `sum_links_93`. The two sides differ by two even at the least
favourable endpoint. Relabelling the support on 67 labels preserves
the degree bounds and loads. The ambient host stays at its original
order throughout the exterior argument.

## What remains at support order 24

The first exterior bound with pool size at most 29 gives load at most
16 at an eight. At a nine, pool sizes through 20 give at most 14
by the same argument. For 21, 22 and 23 the private credit bounds
from the script with $h=6$ are 47, 45 and 38, again sufficient.
A ten seeing no large neighbour has load at most ten, otherwise
the exceptional ceiling is eleven. With the new ceiling seven at
elevens, reverse the loads to get $11E+3T+9B\le384$.
Since $T=E-24+L-2B$, this gives $E\le32$. If $B>0$, an eleven
sees at least four lights and $E\le30$, so $e\le111$.

### An eleven has at most five light neighbours

Suppose an eleven has at least six lights. There is a heavy position
since nine or more lights would cost at least $120+22+90>222$ in a
loss and otherwise all selections retain, contradicting
[eleven_heavy](../WitnessOrder/SmallStars.lean).

A lost heavy selection would miss at least seven positions. Eight
missing positions including the selected heavy cost at least
$120+22+112+2-32=224$ by Mantel. Thus exactly six lights and the
heavy are missing. The four survivors have load at most six and
must pay at least two exits by firmness. The excess of their load
over four is therefore exactly two. Select a survivor paying an exit.
If kept, deleting that position gives a firm ten-link, with a cut of
three against seven and at most one exit by the original stability
inequalities. If lost, the four new survivors have load at most five
because the selected vertex has weight at least two. Both outcomes
are impossible.

Each heavy selection therefore retains and its dropped lights form a
block of size at most two. As in the twelve-link argument, uncovered
lights form a closed part. If nonempty, both that part and its
complement in the original link have size at least four by
[small_part](../WitnessOrder/Reach.lean). After a heavy selection
the firm ten-link excludes sizes four, six and seven for that part.
Size five would leave a covered light because there are at least six
lights. Select a heavy whose block contains a covered light, and
delete those two positions. Their complement contains the retained
link and is firm, contradicting the closed five against four.
Thus all lights lie in blocks. By spread each light has at most one
light neighbour. The weighted count used above now gives at most
as many lights as heavies, a contradiction.

It follows that the only possible eleven-link counts at degrees
8–11 are $(4,7,0,0)$, $(5,6,0,0)$ and $(5,5,1,0)$. Hence
$4L\le6T+10B$ by strong receipts and the bounds on clients.
When $B>0$ impose $L\ge4$, $N\ge5$, $4B\le8L$, $5B\le9N$.

### Remaining degree vectors in this relaxation

Intersect these tests with the [initial projection](Order93.md#what-the-census-retains).
For each column $B$ and row $E$, the entries give **all** integer $L$
in the listed inclusive interval. Recover $T=E-24+L-2B$ and
$N=24-L-T-B$. A dash means no vector.

| E | B=0 | B=1 | B=2 | B=3 | B=4 | B=5 | B=6 | B=7 |
|---|---|---|---|---|---|---|---|---|
| 24 | 5–12 | 5–10 | 5–10 | 6–11 | 8–11 | 10–12 | 12 | — |
| 26 | 3–11 | 4–9 | 4–9 | 4–10 | 6–10 | 8–11 | 10–11 | 12 |
| 28 | 0–10 | 4–8 | 4–8 | 4–9 | 4–9 | 6–10 | 8–10 | 10–11 |
| 30 | 0–9 | 4–7 | 4–7 | 4–8 | 4–8 | 4–7 | 6 | — |
| 32 | 0–2 | — | — | — | — | — | — | — |

The 23-specific loss ceiling 106 fails even at $E=24$ here, where
$e=108$. The local census at 23 cannot simply be reused. These are
aggregate survivors only, with no claim that any actual witness or
host exists. In particular this calculation does not exclude order 24.
