# What it costs to enforce joint link demands

A deletion used to clear a join can also destroy the large selections
which avoid an independent set. Charge the deletion once. The second
effect can pay back **more than the entire opening**, even if the set
misses an original maximum and passes every deletion test through an
arbitrarily prescribed depth.

Section 2 gives the exact common transversal for a join with copies.
Section 3 applies it to the vertices enforcing the incompatible product
of [TraceJoins](TraceJoins.md). Section 1 can give an extra unit in the
maximum-order test even before solving the join.

## 1. Avoidance with a separated pair

Let $G$ have maximum order $n=L(C)$ at intrinsic safe cap $C$.
Safety excludes triangles and bare edges of the graph being tested.
For a graph $K$ and independent $I$ put
$$
 a(K,I)=\max\{|S|:S\text{ safe in }K,\ S\cap I=\varnothing\}.
$$
Keep tips in $I$ when computing this rank. For $K=G-D$, $|D|=k$,
$$
                         a(K,I)\ge C-k.                          \tag{1}
$$
Indeed adding $k+1$ independent copies each seeing precisely $I$
creates no triangle. An excess must use copies, leaving a safe set
avoiding $I$ of size at least $C-k$.

Suppose distinct $p,q$ in $K$ have disjoint anticomplete links
after omitting each other. Put $K^-=K-pq$, whether or not the edge
is present. Make $pq$ bare by adding it if absent, and add a point
on the union of the links, obtaining $K^+$. For **every** independent
$I$ outside the pair,
$$
                        a(K^+,I)=a(K^-,I).                       \tag{2}
$$
This is [distance recovery](DistanceRecovery.md) with avoidance.
No old bare edge of $K^-$ gains a tip. A selection using the new
point can replace it in $K^-$ by a missing pivot. Its bare neighbours
and blocking pairs were excluded. Conversely any avoiding selection
in $K^-$ using both pivots can replace one by the new point, since
both links were clear of blockers. All other selections carry over.

In particular if $s(K^-)$, the intrinsic safe rank, is at most $C$,
then $k\ge1$ by maximum order and
$$
                       a(K^-,I)\ge C-k+1 .
$$
Indeed add $k$ copies to $K^+$ and apply (2), also with the empty
row. For nonadjacent pivots this buys one unit directly in (1).
For an existing edge, whenever $a(K,I)=C-k$, the erasure must
either give a $(C+1)$-set, or an avoiding $(C-k+1)$-set. In either
case the indicated set uses both pivots. The first alternative
need not avoid $I$. For example, join the apices of two disjoint
triangles by a bare edge, and let $I$ take one nonapex per side.
The avoiding rank is three before erasure and four afterwards.
The unrestricted rank is four in both graphs.

More generally $h$ successive gluings on nonadjacent pairs away
from $I$ raise the bound in (1) by $h$. Decode in reverse order.
For instance if $k$ vertices separate the links to distance at
least three after opening $p,q$, delete $p$ as well. For any
remaining first neighbour $x$ of $p$, the pair $x,q$ now has
distance at least four. Thus even when $pq$ was present, deleting
$p$ costs no unit in (1) for rows avoiding $x,q$. This does not
assume supports persist after subsequently deleting $q$.

## 2. Paying a join with the same deletion

Use the least failing cap $C$, $n=L(C)>M(C)$, where $M$ is the
triangle-free order function. Open $p,q$ and delete $Y$, leaving
$H$ with links $A,B$ at distance at least three. Fix an independent
$I$ in $H$. For a further deletion $Z$ let $K$ be any four-clique-free
join obtained from $H-Z$ by adding only contacts between $A,B$,
keeping $I-Z$ independent. Write $s(K)$ for its intrinsic cap.
For $0\le d\le C$ put
$$
 b_d=n-M(C-d)-2\quad(d>0),\qquad b_0=-2.
$$
If $s(K)\le C-d$, then
$$
 \boxed{\quad |Y|+|Z|-\big(C-d-a(K,I-Z)\big)\ \ge\ b_d .\quad}    \tag{3}
$$
Install exactly the parenthesized number of copies seeing $I-Z$.
The resulting cap is at most $C-d$ and the price follows by order.
For $d=0$ use maximum order, for $d>0$ smaller-cap comparison.
For a join costing $h$ vertices beyond the ordinary one-drop budget,
**every independent set in the output misses a safe selection of
size at least $C-1-h$**. At equality of costs every such set must
miss an intrinsic maximum.

### One transversal, including the enforcers

Fix $0\le r\le C-d$. We want $r$ copies and target cap $C-d$.
Use exactly these two families of originally safe subsets of $H$:

* all sets of size $C-d+1$,
* sets disjoint from $I$ of size $C-d-r+1$.

For each support policy $R$ and mask of [TraceJoins §1](TraceJoins.md)
exclude cells inside $I$ as well. For clarity the full algorithm is
as follows.

1. $R$ specifies the internal link edges allowed to receive new tips.
   A mask omits a corner of every rectangle on two opposite link edges.
   Lift each listed set by choosing an actual common tip in $H$ for
   each selected old edge outside $R$. Keep all choices as separate
   records with the set and its tips as physical support.
2. Give each record all actions inside its selected set, either a
   cell required bare or two clashing cells (same coordinate and
   adjacent opposite coordinates). Respect the mask. Disallow clashes
   outside the support policy and clashes at required bare cells,
   both within and between actions.
3. For each minimal family with no compatible action choice take
   the union of its physical supports. Let $\tau_{d,r}$ be the minimum,
   over policies and masks, of the transversal number of these unions.

Then $\tau_{d,r}$ is exactly the least $|Z|$ allowing this operation.
A deleted vertex kills an entire record if it hits its support,
including a chosen tip. The surviving records retain all their
actions. Hitting every core union is equivalent to compatible choices
on the surviving records. Their union is a valid join, since every
new triangle uses two clashing cells, every new four-clique would
fill a forbidden rectangle, and old edges gaining tips were marked
in $G$. A surviving violation of either bound would therefore have
a surviving record killed by its action. Conversely take the installed
cells as mask and the edges actually receiving tips as policy.
Every surviving record then has its selected old edges supported,
so must be killed by a bare cell or new triangle. The two size
tests are exact since copies are independent and all can accompany
any avoiding selection. In particular **mixed cores count** even
when the two lists separately admit installations.

Thus at first failure
$$
                    |Y|+\tau_{d,r}\ge b_d+r.                     \tag{4}
$$
For an ordinary optimal transversal at $d=1$ with excess
$h=|Y|+\tau_{1,0}-b_1$, taking $r=h+1\le C-1$ forces at least
one additional deletion even after reoptimizing the wiring.
Equivalently, after that ordinary transversal, for every fixed
policy and mask still solving the ordinary list there must be
a surviving insoluble core involving an avoiding record of size
$C-1-h$. This gives a concrete test on the *same* deletion and
the same support witnesses. No assertion that the new core consists
entirely of avoiding records is needed.

### A support test without listing the lifted records

Fix a wiring on $H$ and write $F$ for the resulting graph of cap
at most $C$. It need only be four-clique-free and keep $I$ independent.
A particular wiring after deleting $Z$ can also be tested this way
by using its cells alone before deletion. No additional four-clique
can appear since all four corners would have to survive.

For every inclusion-maximal safe $T$ of $F$ avoiding $I$ (maximal
among avoiding sets), let $L_Z(T)$ have vertex set $T-Z$ and the
selected edges whose **entire** common neighbourhood in $F$
lies in $Z$. Then
$$
 C-a(F-Z,I-Z)=\min_T\big(C-|T|+|T\cap Z|+
                               \operatorname{vc}(L_Z(T))\big).    \tag{5}
$$
Indeed every residual safe selection extends in $F$ to such a $T$.
Inside $T-Z$ the only new conflicts are these bare edges. The same
test with empty row gives the ordinary cap. Thus (3) prices lost
supports even on avoiding selections that were smaller to start
with. For a qualifying one-drop join costing $h$ above budget,
some avoiding $T$ must have the sum in (5) at most $h+1$.
For the original graph and (1) the sum is at most $k$. In particular
a violation there requires support loss on **every** avoiding top,
if any exist. An independent row hitting the visible option choices
alone provides no such guarantee.

## 3. Arbitrary depth before the same enforcing row pays

Here is a modification of the product obstruction. It separates
the two tests on **one fixed row**. It does not satisfy all the
maximum-order hypotheses.

Choose $g\ge1$. Take triangle-free links $A,B$ of orders $a,b$
and vertex cover numbers $u,v$ with $u,v\ge g+2$. Require an odd
cycle of length $l$ in $A$ and $\chi(B)>2l$. As in TraceJoins the
shadow construction gives these chromatic numbers, and adding
disjoint edges can increase the cover numbers without limit.
Take $g$ independent spare tips complete to each respective side,
plus the two pivots $p,q$ complete to their own sides and joined
by a bare edge. Write $U$ for both links and all spare tips.

Use the [TraceJoins §4](TraceJoins.md) switches on $U$ for the full
product of link edges. Change the number of levels to
$$
                         m=a+b-4 .
$$
Let $I$ be **all options in all levels**. These are independent.
For $h$ options per level write $P$ for the total number of private
length-three paths and $J=P+m(h-1)$. For any safe exact base
selection $S$ on $U$ and the pivots the total optimum is
$$
       J+|S|+m\,{\bf1}\{S\cap U\subseteq e\cup f
                  \text{ for some }e\in E(A), f\in E(B)\}.        \tag{6}
$$
Avoiding $I$ removes the bonus. Indeed each path pays one interior
point unless both terminals occur, and choosing $t>0$ options in a
level loses $t-1$ of its switch edges. The same formula holds after
deleting any tips or pivots, using intrinsic base safety. At a
deleted terminal the private internal edge remains and still pays
one even if the option is selected.

The cap is $c=J+a+b$. Without the bonus, taking any tips on a side
(including its pivot) restricts that side to an independent set
and adds at most $g+1$ points, strictly losing against the whole
link. With bonus the base contributes at most four since each
selected pivot costs an endpoint. Both bounds are attained. In
particular $A\cup B$ with a baseline completion is a maximum
avoiding $I$. After opening $p,q$ every edge pair is still a
maximum trace. No join alone lowers cap. Indeed label each $B$
vertex by consecutive positions of the odd cycle having equal
contact bits, together with that bit. Equal labels on adjacent
vertices give a four-clique for bit one and a surviving supported
edge pair for bit zero. This would give a $2l$-colouring.

**First failure of (1) for this row.** After *any* $k\le g$
vertex deletions the displayed avoiding maximum minus the deletions
is intrinsically safe. Each link edge still has a tip among its
$g+1$ original tips. The other selected points use only bare
gadget contacts and contribute no selected edge. Thus even deleting
arbitrary switch or path vertices cannot expose a violation before
$g+1$. Delete the $g$ spare tips of $A$ and $p$. Now the edges of
$A$ are bare. By (6) avoiding $I$ pays at most $J+a-u+b=c-u$,
attained with a maximum independent subset of $A$ and all of $B$.
Since $u>g+1$, this is the exact first deletion depth violating
(1) for $I$.

**Funding the smaller-cap join.** Open both pivots and delete those
same $g$ spare tips. Use no new crossing cells. The avoiding rank
is still $c-u$. The bonus now permits at most three base points,
attained by one endpoint on $A$ and a whole edge on $B$. Thus the
intrinsic cap is exactly $c-1$. Install $u-1$ copies on $I$.
The final order relative to the original is
$$
                         (u-1)-(g+2)=u-g-3
$$
at cap $c-1$, unbounded even with $g$ growing. Deleting both sets
of spare tips instead gives cap $c-2$, avoiding rank $c-u-v$ and
net gain $u+v-2g-4$ after copies. These are actual output graphs,
independent of any numerical Ramsey estimate.

There is a simpler failure of maximum order on a **different**
row. Add one link vertex to $I$. This remains independent since
option paths are subdivided. It meets all maxima, by the strict
loss for taking tips without bonus. This example isolates the
depth issue for an enforcing row and supplies no counterexample
to the universal test. Finding an affordable combined transversal
in an actual first failure remains open.

[Checks](enforcement_price.py) test the physical gluing and avoidance
bound on controls, the two-list price on small joins, and (6) with
changing support on a factored switch control.
