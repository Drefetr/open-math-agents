# Ten marked spokes repair Rise

**Theorem (paper proof).** On every [Rise](Rise.md) host, keep the fifteen
sites, their graph, the prescribed contacts, disjoint rows at adjacent
sites and the induced exterior. Allow paid marks on added spokes while
keeping every prescribed spoke bare. For each of the four choices of
ordinary classes there is an output with the original safe cap $C$,
no four-clique and strictly fewer marks. **Ten marked spokes are necessary
and sufficient**, all ten can be paid by deleted hub marks, and the
minimum number of added contacts is twelve.

There are two distinct restrictions concerning site 6.

* Under the literal [Guard §1 rule for spending lost hub marks](../../JointRepair/Guard.md),
  only site 6 can have a nonindependent row and every prescribed spoke
  stays bare. **Rise still blocks that rule.** In fact every successful
  repair keeping prescribed spokes bare must mark spokes at site 0.
* If site 6 alone can have a nonindependent row and we can also pay for
  marks on prescribed spokes, a second repair works with ten additions
  and thirteen marked spokes.

Both repairs keep all site edges bare and leave the intrinsic marks of
D unchanged. The second repair uses three additional deleted root marks.
Neither construction assumes first-failure minimality.

## The two edits

Use the notation and graph of [Rise](Rise.md), including
$m=m_1+m_2\ge13$ and $C=t+8+10m$. Take a block of larger weight $h$
(either in a tie), so $h\ge7$. Choose a representative in each of its
five U and five V parts. Denote those ten vertices by Z. Write $u_0$
for the representative of $U_0$ and choose $w_0\in W_0$ of this block.
These lower-case labels refer to block vertices.

| Repair | Additions to the ordinary rows | Marked spokes |
|---|---|---:|
| Preserve prescribed bareness | Z at 0, $w_0$ at 1, $u_0$ at 3 | 10 |
| Use only site 6 | Z at 6 | 13 |

In the first edit sites 0, 1, 3 originally have empty rows. Sites 0
and 3 are nonadjacent, and site 1 gets a point outside Z. In the second
edit site 6 starts with A, possibly enlarged by $s_u$. No block vertex
is in any ordinary group. Thus adjacent rows stay disjoint in both edits.

The graph induced on Z is a pentagonal prism, hence triangle-free without
isolates. Only the three colour contacts $b_0,b_1,b_2$ of A see Z, and
each sees an independent colour class there. The row at 6 therefore
remains triangle-free even in the second edit. A four-clique with one site
would require a triangle in its row, and a triangle with two or more
sites is impossible. This proves clique exclusion.

Every edge of the prism already has witness $d$ in D, as does each edge
from an A colour contact to Z. These are all the edges inside site rows.
Hence no exterior edge gains a mark. In the first edit exactly the ten
spokes from 0 to Z are marked. In the second these ten marks are at 6,
together with the three spokes to the colour contacts. In either case
match the ten marks to the deleted $az$ for $z\in Z$, marked via a prism
neighbour. Match the three further marks when needed to $ub_c$, marked
via $y$. All these deleted edges are distinct and $yv$ is still lost.
Thus the mark count drops strictly, also with oriented counting.

## Why a single representative per part suffices

A safe output selection consists of an intrinsically safe $E\subseteq D$
and an independent site list I, with further restrictions from spokes.
Write $k=|I|$. The two arms $A\cup\{s_u\}$ and B together still contribute
at most $t$ by the bare joins in Rise. The contribution of $H\cup Q$
is at most five by the bare join $H_0,Q$. This leaves the two blocks
and just four points $r,d,z,s_x$ to count.

A block of weight $b$ contributes at most $10b$, with equality requiring
two **whole** parts in each column. If a point seeing all its ends is
selected, the two pentagons allow at most four end parts in total, hence
a loss of at least $b$. In particular the blocks together with the four
points contribute at most $10m$. Selecting $r$ or $d$ costs at least
$m$ across both blocks. Otherwise $z,s_x$ each cost their own block's
weight, in different blocks.

**If the heavier block falls short of $10h$, these blocks and four points
together contribute at most $10m-1$.** Indeed, any of the four points
seeing all heavy ends costs at least seven for a gain of at most four.
In their absence at most the single point special to the other block
can be present, and it pays for itself there. Thus always $|E|\le C-3$,
and a loss in the heavier block gives $|E|\le C-4$.

Selecting the site bearing Z forces just such a loss. Under equality
every column would supply at least one selected end representative,
giving at least five in Z. They would have to be independent because
the site is selected, whereas the two pentagons allow at most four.
For the first repair selecting both 1 and 3 also forces a loss, since
their bare ties exclude a point from each of two different parts of
column zero.

For completeness, the site profile in [bare.py](../../JointRepair/bare.py)
gives the following accounting, independently checked in [paid.py](paid.py).

* At most three sites are paid for by $|E|\le C-3$.
* A list of size five or six uses both the H and Q groups. These spokes
  stay bare, so $|E|\le t+10m=C-8$. There is no longer list.
* For four sites the ordinary returns of Guard §1 suffice outside
  $\{0,3,6,12\},\{0,6,7,14\},\{0,6,12,14\},\{1,3,6,12\}$
  whenever selected prescribed spokes are bare. Indeed each used group
  excludes its class and the ordinary root guards hold by Rise. The
  first repair handles the first three exceptions via 0 and the last
  via 1 and 3. In the second repair **every** four-list using 6 forces
  the heavy loss. This includes all exceptions and avoids assuming that
  selecting 6 excludes A.

Equality in both repairs follows by selecting B, H, all ends of both
blocks and sites 12, 13, 14. The old portion is the first Rise trace
of size $C-3$ and the three sites are independent with only Q contacts.

## Optimality with prescribed spokes bare

Consider any four-clique-free augmentation keeping the prescribed spokes
bare, and the list $\{0,6,12,14\}$. Each site in it has a neighbour in
each of the B and H groups, so none can touch B or H. Sites 6, 12, 14
cannot touch block vertices either. Each block point sees a prescribed
A or Q contact in the corresponding row, which would mark that contact.
Only site 0 can interfere with the first Rise trace.

In a column its row can meet at most two parts, since three would make
a four-clique with the site. We seek one whole part to omit per column
so that the retained row points have marked spokes and are independent.
Process the two blocks separately.

1. If at most one part is touched, omit it or an arbitrary part if none.
2. If W and one end are touched, omit that end. The retained W contacts
   are marked via the omitted end and have no edges to other columns.
3. In every column with both ends touched, retain one end and W. All
   retained contacts are marked via the omitted end. To avoid edges
   between retained contacts it suffices to alternate the retained end
   type along consecutive columns of this kind.

Unless **all five** columns in some block have both ends touched, the
induced runs in each pentagon are paths and this procedure succeeds.
Take the retained parts, B and H. They form an intrinsically safe
$C-3$ selection by Rise. Adding contacts can only promote marks inside
D, and the selection has no edge in the row of 0. Its contacts there
are marked, and the other three sites miss it. This forces size $C+1$.

Consequently a successful row 0 touches both ends of all five columns
of some block. These ten distinct contacts are marked via their opposite
ends. This also rules out the literal site-6 rule, independently of
budget. To see why two further additions are needed, use the list
$\{1,3,6,12\}$. Again all four rows miss B and H and only 1 and 3
can touch block points. With at most one additional contact between
those two rows, omit its part and use the first trace again. This
proves both minima simultaneously.

## Reproduction and scope

Use Python 3.10+ with assertions and the pinned JointRepair modules.
The shared constructor is now exposed as build in [rise.py](rise.py).
Run the original host audit there as well as the paid verifier.

~~~text
python -B rise.py
order 233 prices 10 9 9, paths 3 3, marks 4173 2923
ordinary maximum 13 block maxima 10/9 times (7, 6) host cap 143 trace sizes [140, 140, 140]
local omissions 243 x 243, enlargements 4, site lists 366 universal output cap 144

python -B paid.py
column patterns 16807 unique obstruction [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
t 5 weights (7, 6) 4 enlargements, cap 143 marks 4173 to 2933 or 2936
t 5 weights (1, 12) 4 enlargements, cap 143 marks 5673 to 4433 or 4436
t 6 weights (12, 1) 4 enlargements, cap 144 marks 5677 to 4433 or 4436
t 7 weights (7, 7) 4 enlargements, cap 155 marks 4656 to 3318 or 3321
~~~

The pattern check uses one bit per part in U,V,W order and tests all
$7^5$ rows meeting at most two parts per column against the $3^5$
omissions. Within a touched part all points have identical block
neighbours. The check requires omission of local isolates, which is
sufficient even if outside witnesses mark their spokes. It confirms
the unique exceptional pattern in the proof. The verifier also checks
all 366 independent lists, the four bonus points, full-column choices,
the two edited graphs for every enlargement, all mark changes, payment,
clique exclusion and equality witnesses. These finite checks supplement
the family proof. No new compiled Lean result is claimed.

This excludes Rise from minimum-marked failures at its stated order and
cap. The open structural question is whether another mixed host can
defeat paid rows at arbitrary sites with a strict total mark budget.
