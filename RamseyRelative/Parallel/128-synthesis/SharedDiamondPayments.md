# One pivot can release a whole set of exterior tips

In [DiamondReturns](DiamondReturns.md) each pivot chose one
exterior tip. Here the same omission can pay for **every**
eligible tip at that pivot. The order test counts distinct
tips. It also allows a common payment against the additional
blockers of different diamonds. A triangle among the candidates
needs at least two active pivots, even if one pivot has
arbitrarily many candidates.

## 1. The return graph after a simultaneous switch

Let $G$ be four-clique-free with safe cap $C$. Safety excludes
bare edges and triangles. Use an independent opening $P$ of
size $p>0$, an optional disjoint deletion $Y$, and one
intrinsic maximum $T$ of $H=G-(P\cup Y)$. Write $d=C-|T|$.
All return tests below use the original forbidden cliques,
including all original tips.

Choose $D\subseteq T$ to omit in the comparison, put
$T_0=T-D$ and $b=d+|D|<C$. Assign each participating pivot
$x$ **one** $a_x\in T_0$ such that $T_0-a_x+x$ is safe.
An offer to $z\in V(H)-T$ by $x$ requires

* $z$ and $x$ are both tips of some edge $a_x c$ in $T$,
* $T_0-a_x+z$ is safe.

The edge may depend on $z$. Its tips are nonadjacent.
In fact only nonadjacency and adjacency to $a_x$ are needed
besides the safety tests. Let $A_z$ be the nonempty set of
pivots offering $z$ and $V_z$ those participating pivots
adjacent to $z$. These lists are disjoint. Write $U$ for
the distinct tips under consideration.

Activate any subset $S$ of participating pivots. Set
$$
 R_S=(T_0-\{a_x:x\in S\})\cup S,\qquad
 U_S=\{z\in U:A_z\cap S\ne\varnothing,\ V_z\cap S=\varnothing\}.
$$
The set $R_S$ is safe by independence and has deficit
$b_S=b-|S|+|\{a_x:x\in S\}|$. Each point of $U_S$ can
individually join it. Several points using the very same
pivot have cost that pivot just **one** omission in total.

On $U$ record a triangle of $G[U]$ if one of its edges has
a tip in $T_0$. Call the family $\mathcal B$. For fixed $S$
it suffices to keep records inside $U_S$ whose witnessing
tip still lies in $R_S$. Write $\mathcal B_S$ for this
smaller family.

**Comparison.** At a least failure,
$$
               |U_S|-\tau(\mathcal B_S)\ \le\ M(b_S),            \tag{1}
$$
where $\tau$ is vertex cover number and $M(j)$ is triangle-free
Ramsey order at independence number at most $j$.

Indeed take the induced graph on $U_S$ minus a cover. No
originally bare pair becomes supported. Every edge with a
tip in $R_S$ is now bare, since no such tip can be an active
pivot and every obstructing triangle was hit. All internal
triangles persist on surviving vertices. Thus every intrinsic
safe selection can be added to $R_S$. Its size is at most
$b_S$ and smaller-cap comparison applies, including the
empty case $b_S=0$.

For an arbitrary order, assuming comparison through $b$, let
$r$ be least with $M(r)\ge |U_S|-\tau(\mathcal B_S)$.
Then the actual graph $H$ has cap at most
$$
              C-r+|D|-|S|+|\{a_x:x\in S\}|.                     \tag{2}
$$
Only $P,Y$ are physically deleted. One may use a different
comparison on each maximum. At a least failure
$p+|Y|\ge M(d)+1$ by disjoint union and comparison on $H$
when $d>0$, and trivially when $d=0$. Hence a certified
drop in (2) with Ramsey order at least the bill contradicts
the failure, even at equality.

## 2. Counting every offer without choosing its recipient first

For any distribution of $S$, set $q_z=\Pr(z\in U_S)$ and
$q_B=\Pr(B\subseteq U_S)$ for $B\in\mathcal B$. Then
$$
             \sum_z q_z-\sum_{B\in\mathcal B}q_B
                    \le \mathbb E M(b_S)\le M(b).               \tag{3}
$$
This follows by hitting each surviving record separately in
(1). It does not multiply individual survival probabilities
to price a joint event. With independent activation probability
$\theta$, $q_z=(1-\theta)^{|V_z|}(1-(1-\theta)^{|A_z|})$.
For a triangle $B$ first forbid $\bigcup_{z\in B}V_z$, then
require a hit in each of the three remaining offer lists.
The lists can overlap, so inclusion and exclusion gives
$$
 q_B=\sum_{I\subseteq B}(-1)^{|I|}
       (1-\theta)^{|(\bigcup_{z\in B}V_z)\cup
                               (\bigcup_{z\in I}A_z)|}.
$$

For a simple bound designate just one offer $x_z$ per tip and
use these singleton lists for activation. Write
$L=\max_z |V_z|$ (zero for an empty family). Each triangle
uses at least two distinct designated pivots: the tips
assigned to $x$ all lie in the triangle-free neighbourhood
of $a_x$. Thus $q_B\le\theta^2$. For
$0<\theta\le1/(2(L+1))$ this gives
$$
          \tfrac12\theta |U|-\theta^2|\mathcal B|\le M(b).       \tag{4}
$$
For example if $M(b)>0$ and $|U|\ge8(L+1)M(b)$, take
$\theta=4M(b)/|U|$ to obtain
$$
                    |\mathcal B|\ge |U|^2/(16M(b)).             \tag{5}
$$
More importantly, even deleting a transversal of the original
family before sampling gives
$$
       \tau(\mathcal B)\ge |U|-4(L+1)M(b).                       \tag{6}
$$
Apply (4) with maximum allowed $\theta$ to the surviving
triangle-record-free subfamily. The endpoints of a maximal
disjoint triangle packing cover the family. These triangles
are on actual exterior tips, not on indices for mixed
contacts. Their witnesses in $T_0$ can repeat.

## 3. A joint test for the two obstructions

Even before requiring the two safety tests in Section 1,
list distinct candidate tips, each with a designated pivot,
payment and spine as there. Keep one payment per pivot.
For each candidate $z$ list every original blocker on $T$
of $z$ or $x_z$ that misses $a_{x_z}$. These are singletons
or pairs. Record also the triangles on the candidate tips
with at least one edge tipped in $T$.

Pack greedily two kinds of records, using separate physical
resources on the two sides:

* one candidate together with one of its listed blockers,
* three candidate tips of a recorded triangle and one actual
  witness in $T$ for any of its tipped edges.

Include every choice of witness. Use no candidate twice and
no point of $T$ twice, even as a witness. Stop at
maximality or after $h$ records, where $d+2h<C$.

If fewer than $h$ records were packed, take all used points
of $T$ as $D$, including the triangle witnesses. Discard
the used candidates. For an unused
candidate whose payment lies in $D$, the pivot and tip already
pass on $T_0$. Such pivots can be activated with **empty**
payment. Keep the original $a_x$ for the triangle-free
neighbourhood argument, allowing its absence from $T_0$.
The formulas above simply count the distinct nonempty
payments. Every remaining blocker has been hit, and no
triangle on remaining candidates has a witness in $T_0$. Hence
$$
                 |U|\le 3(h-1)+4(L+1)M(d+2h).                  \tag{7}
$$
Here $U$ is the initial candidate list and $L$ may be bounded
by $\max_z |N(z)\cap P|$. In particular above this threshold
there are $h$ disjoint records in the stated sense on the
**same** selection. This combines the two alternatives even
if different candidates fail for different reasons.

If one also forbids reusing a designated pivot across
records, replace $3(h-1)$ in (7) by the sum of the largest
$3(h-1)$ assigned list sizes (padding with zeroes). Indeed
after a maximal packing discard all candidates assigned to
any used pivot. The same proof applies. In the original
version the pivots and the spine endpoints are annotations
and may repeat unless themselves charged as points of $T$.

For the sampled pool of DiamondReturns Section 5 without
preliminary deletion, $L=O(\log C)$, $p=\Theta(C/\log C)$
and $d=O(\sqrt C)$. Taking $h=\lfloor\sqrt C\rfloor$,
[Ramsey growth](RankLoss.md) makes the right side of (7)
$O(C)$, uniformly in the assignment. Thus a superlinear
number of distinct candidate tips forces this packing.
There is no assertion that every such pool has so many
tips. CommonTipPacking allows a preliminary deletion and
cannot be substituted for that missing assertion.

## 4. One pivot per spine, arbitrarily many gains

For integers $m\ge1,r\ge2$, form $m$ disjoint edges
$a_i b_i$ with tips $x_i,z_{i1},\ldots,z_{ir}$. For each
$z$ among the $mr$ exterior tips add one gate $g$, its
private point $f$ and the triangle $gzf$. Give $g$ two
additional private leaves. No other edges occur. This is
four-clique-free. Open all $x_i$ and gates, an independent
pool of size $m+mr$.

In the remainder the leaves are isolated and $zf$ is
bare. At most two spine points and one point per $zf$
can occur per component, apart from leaves. The maximum
$T$ taking both spine endpoints, all private points $f$
and all leaves is unique: taking any $z$ forces the loss
of a spine endpoint. Thus $|T|=2m+3mr$.

In the original graph a gate can always be replaced by
its two leaves in a maximum. Each component outside the
leaves and private points contributes at most $r+2$,
attained with one spine endpoint and every tip. Consequently
$C=|T|+mr$. Activate all $x_i$ with payments $a_i$. No
gate participates. All $mr$ tips can return at once because
$zf$ is originally marked and no gate is present. Formula
(2) with the independent tip graph gives the inverse Ramsey
bound, and direct return gives the exact $mr$ drop. Even
the elementary disjoint credit $M(mr)\ge 2mr$ pays the bill.

On that very maximum each gate has two singleton blockers
and no joint move. Restricting to one exterior tip per
pivot as in DiamondReturns gives at most $m$ gain. For
$r>m$ even $M(m)\le m(m+1)<m+mr$ by greedy colouring at
maximum degree at most $m$. Thus disjoint credit from that
restricted menu alone falls short of the very same bill. Even
returning arbitrary exterior tips without any opened
vertex gains only $m(r-1)$ when original supports are
frozen. This separation concerns the stated exchange
menus. It is below extremal order.

[Checks](shared_diamond_payments.py) test activation,
the joint probability, the record charge and the control.
