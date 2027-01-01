# An exact order formula on minimum cuts

Edge minimality rules out singleton packet prices on an entire
first transversal. With only the rank and minimum-cut hypotheses,
the minimum-cardinality qualification in
[RecalledPackets](RecalledPackets.md) can be met, even with a
**unique** first cut and with every subsequent minimum choice allowed.
There is also a barrier. On connected marked graphs approaching
Ramsey order, the best order gain from deleting arbitrary other
vertices and rebuilding the first labels can have either sign for
nontrivial operations. We compute the optimum including the identity.
The positive example gains a constant fraction of the entire opening
bill, on every minimum chain at the indicated depth.

The construction isolates the missing input. One needs a sufficiently
cheap **cumulative** loss of rank outside the first cut, or a change
of contacts beyond full copies. The size and private witnesses of
the first cut by themselves do not ensure this. The examples have
redundant marked edges, and fail the extremal hypotheses of a true
counterexample.

## 1. What edge minimality already decides

Use the [maximum-order choice](DistanceRecovery.md), then minimize
marks and then bare edges. A maximum means a safe set of size $C$.
Let $J$ be **any** transversal of these maxima, with no independence
or minimum-size assumption. For each edge $xz$ from $x\in J$ to
$z\notin J$ there are maxima
$$
                     T+x,\qquad T+z
$$
with the very same $(C-1)$-set $T$, and
$T\cap(J-\{x\})\ne\varnothing$.

Indeed erase $xz$. An excess of size $C+1$ must appear, or a mark
or bare edge was saved at equal order and cap. The only original
conflicts in the excess must contain both endpoints. Deleting
either endpoint therefore gives the two original maxima. The one
through $z$ forces the assertion.

In particular **the singleton packet price cannot hold on the
whole first cut**. If every maximum used exactly one member of
$J$, even one crossing edge would contradict the display.
A minimum cut of maxima is proper for $C\ge2$, and the graph
is connected by the maximum-order diameter theorem. More
constructively, with exact singleton traces any marked crossing
edge can simply be erased at unchanged cap. Even for a packet
$P\subseteq J$ with at most one member in each maximum, every
edge from $x\in P$ to outside $J$ demands an exchange of the
displayed kind with a point of $J-P$ retained in both maxima.
The extra point can depend on the edge.

There is a further restriction on an independent $J$. For each
**marked** crossing edge $xz$, one can demand some
$y\in T\cap J$ such that $x,y$ have a common neighbour other
than $z$. In $G-xz$ add all edges from $x$ to members of
$J-\{x\}$ having no common neighbour with $x$ there.
They create no triangle, even together, by independence.
An excess is still forced by strict mark descent and is safe
before those additions as well. The added bare contacts exclude
all their other endpoints from the excess. Apply the exchange
argument to this same excess. In particular if a marked $x$
has just one possible co-occurring label $y$, they share a
neighbour, and **every** common neighbour $w$ is marked at $y$.
For the latter assertion use the original exchange on $xw$
even if it is bare. Its maximum through $w$ contains $y$, so
$yw$ cannot be bare.

This distinguishes a minimum **frozen** first cut from a deletion
that lowers intrinsic rank only by withdrawing tips. The latter
need not hit all original maxima, and the argument does not impose
a transversal hypothesis on it. Nor does the display exclude a
packet in a later cut or spread over several cuts.

## 2. A variable graph inside the construction

Safety excludes bare edges and triangles. Recompute supports after
every deletion unless otherwise stated. In a triangle-free graph
write $\alpha$ for independence number and $\tau$ for the fewest
points meeting all maximum independent sets.

Take any finite triangle-free graph $F$ of rank $r$ and integer
$m\ge2$ with $\tau(F)>m$. Fix any $q\ge2(r+1)$.
There are connected four-clique-free graphs $G$ of safe rank $C$
containing $F$ as an induced graph and $m$ independent labels $J$
outside $F$, with all the following properties.

1. Every maximum uses exactly one label, each label occurs, and
   every safe selection with $l\ge2$ labels has deficit at least
   $q(l-1)$. Thus the packet price $p$ of RecalledPackets equals $q$.
2. The **unique** minimum deletion lowering rank is $J$. Its drop
   is one. For the next $r$ steps every minimum deletion lowering
   the current rank is precisely a minimum transversal of the
   maxima of the remaining part of $F$, and conversely.
   This holds for both intrinsic and frozen ranks.
3. Delete $J$ and any other vertices. Restore arbitrary numbers
   of independent copies of each label with all its original
   contacts to the survivors. At unchanged cap the exact maximum
   change of order, over **all** these operations, is
   $$
       \boxed{\displaystyle
       \max_{Y\subseteq V(F)}
          \big\{m[r-\alpha(F-Y)]-|Y|\big\}.}                       \tag{1}
   $$
   In fact the displayed value inside the maximum is optimal
   conditional on the deletion in $F$ being exactly $Y$.
   Deleting even one additional point outside $F\cup J$ makes
   that conditional upper bound strict.
4. For each choice of the data the order ratio $|G|/M(C)$ can be
   taken arbitrarily close to one from below. Here $M(C)$ is the
   maximum triangle-free order at independence cap $C$.

The optimum in (1) is at least zero by keeping the original graph.
The formula concerns order at cap $C$. A zero optimum makes no claim
about smaller-cap operations, permitting other recipients, or
rewiring.

## 3. Robust triangle-free pieces

For arbitrarily large positive integers $L$ one can choose a connected
triangle-free graph $B$ of arbitrarily large rank $s$ and order $M(s)$
such that for every $X$,
$$
                   s-\alpha(B-X)\le |X|/L .                       \tag{2}
$$
Indeed maximize $|B|-L\alpha(B)$ among triangle-free graphs of rank
at most $N$. The objective tends to infinity with $N$ by
[Ramsey growth](RankLoss.md), so the optimizing ranks are unbounded.
Comparison with induced subgraphs gives (2), and at its own rank
the graph has maximum order. Connectivity follows from
[positive-cap gluing](AdjacentClasses.md). Every vertex of $B$
belongs to a maximum, since otherwise adding its independent twin
preserves the cap. We use the elementary bound $\Delta(B)\le s$.

Choose such a graph $B$ with
$L\ge16(m+r+2)$. Choose a root in it. There will be
$P=m(q+1)$ pairs of disjoint copies of $B$. In a pair write
$a,b$ for the roots and $A,B'$ for their respective open
neighbourhoods. The two neighbourhoods are independent.

Choose a further graph $H$ as in (2) of rank $R$, with parameter
$L_H\ge16m(w+r+2)$, where
$$
                      w=16mPs .
$$
Take $R>w$ and choose an independent set $W$ of $w$ vertices
of $H$. Reserve $z\in W$. The rank $R$ can subsequently grow
with all other parameters fixed.

## 4. Contacts and actual witnesses

Give each label $x$ exactly $q+1$ pairs of pieces. In each pair
owned by $x$ do the following.

* Join $A$ completely to $B'$.
* Join $x$ and every point of $W$ to all of $A\cup B'$.
* Join every label other than $x$ to both roots $a,b$.

Join $z$ to one vertex of each connected component of $F$. There
are no more edges. This is connected. The only triangles consist
of one point of $A$, one of $B'$ from the same pair, and their
owner or a point of $W$. In particular there is no four-clique,
all internal edges of the original triangle-free pieces are bare,
and the contacts to other owners' roots are bare.

The cap is
$$
                         C=r+R+2Ps+1 .
$$
Indeed without labels the upper bound is $C-1$, attained by
avoiding $W$ in $H$ and taking arbitrary maxima in the other
pieces. The crossing edges remain supported by $W$ even when
no tip is selected. With just label $x$, in its own pairs take
a maximum containing one root on one side, thus missing that
side's whole neighbourhood. The other side can take any maximum.
In every other pair take maxima avoiding both roots, one per
side. These choices exist by (2), and again avoid $W$ in $H$.
This gives $C$.

If $l\ge2$ labels occur, each of their $l(q+1)$ pairs loses
at least one point. Both roots are forbidden by a different label.
The selected owner excludes taking neighbours on both sides.
A side missing the root and all its neighbours has size at most
$s-1$ by insertion of the root. Thus the deficit is at least
$(q+1)l-l+1=ql+1$. In particular every maximum through one
label is private with respect to the first cut.

### Why the first minimum is unique

Delete at most $m$ points, leaving $k>0$ labels. At most $k$
nonlabels were deleted. Call a surviving label spoiled if at
least one of its pairs suffered a deletion on **both** sides.
At most $\lfloor k/2\rfloor$ labels are spoiled. Choose an
unspoiled survivor. In each of its pairs use an untouched side
for the maximum through the root. On the opposite side avoid
the deletions. In every other pair also avoid the roots.
Equation (2) permits all these choices at full size. Use a
maximum of $F$ avoiding its deletions, possible by $\tau(F)>m$,
and a maximum of $H$ avoiding $W$ and its deletions.
A tip in $W$ survives, and every selected contact of the chosen
label to its own neighbourhood still has a tip on the opposite
side whenever needed. In a pair with an intact root side the
selected contacts can only be on the other side, and the intact
root has a neighbour. Thus the displayed maximum remains
intrinsically safe. Deleting all of $J$ does lower rank by one.

### Why the next minimum cuts are prescribed

With all labels absent and a nonempty remainder $F'$ of $F$,
a closed neighbourhood in $F'$ hits its maxima and costs at most
$r+1$. For any deletion of at most $r+1$ further points, its
effect on the whole rank is exactly its effect on $F'$.
Indeed (2) keeps the other pieces full while avoiding $W$ in
$H$, and a surviving member of $W$ supports every crossing edge.
The additive upper bound still holds by bareness inside pieces.
Hence any minimum deletion is confined to $F'$. It drops rank
by exactly one because restoring any one deleted vertex in a
minimum transversal of a triangle-free graph recovers a maximum.
Induct. The same displayed certificates prove the frozen assertions.

## 5. Exact accounting for arbitrary cuts and multiplicities

Let $Y$ be the deletion inside $F$ and $e=r-\alpha(F-Y)$.
For the lower bound keep everything else and use $e+1$
representatives per label. With no label the cap is automatic.
With one label the loss in $F$ pays for the extras. With
$l\ge2$ represented labels the original deficit $ql+1$ pays
even without counting the loss in $F$, since $e\le r$.
This gives the claimed order change $me-|Y|$.

For the upper bound let $u$ count deletions in the paired pieces
and $v$ those in $H$. Let $p_x$ be the number of installed
representatives over $x$. For each $x$ with $p_x>0$ build a
selection using just that fibre and **all** its representatives.
Use a maximum in $F-Y$ and an independent set of $H$ avoiding
$W$ and its deletions. This last choice loses at most
$(v+w)/L_H$ points and loses none for $v+w<L_H$.
In either case its loss is at most $2v/L_H$.

For each own pair with $i,j$ deletions on the two sides, use
the less damaged side for the root prescription. Take an old
maximum there through the root and discard deleted points.
It still avoids that entire neighbourhood. On the other side
use (2). The loss is at most
$$
                      \min(i,j)+(i+j)/L .
$$
If the prescribed side has lost **every neighbour of its root**,
a selected owner contact on the other side could now be bare.
In that case use the following additional precaution.

Avoid both root neighbourhoods by (2). Their common size is at
most $\min(i,j)$ since the two rooted graphs are identical and
the less damaged side lost the entire neighbourhood. This costs
at most $2(i+j)/L$. Thus in all cases use the upper bound
$\min(i,j)+2(i+j)/L$ for the loss in an own pair.

For each pair belonging to another label, avoid the two roots
at cost at most $2(i+j)/L$ by (2) and integrality, with zero
loss on any untouched side. If $W$ has disappeared completely,
discard one whole side of every such pair as well, to protect
against newly bare crossing edges. The additional loss per
selection is at most $Ps$ in this case, and $v\ge w=16mPs$.
All edges of the selections have now been checked in the
actual output. In particular no deleted tip is used as a witness.

Write $u_x$ for the deletions in pairs owned by $x$.
Comparing each selection separately to $C$ gives
$$
 p_x\le 1+e+u_x/2+2u/L+2v/L_H+v/(16m).
$$
This also holds trivially for a zero multiplicity. Summing yields
$$
             \sum_x p_x\le m(1+e)+5u/8+3v/16 .                    \tag{3}
$$
Subtract $m+|Y|+u+v$ to obtain (1) and the strict loss for
$u+v>0$. The comparisons use separate selections to bound
separate coordinates of one installation. They never require
a common extremizer for incompatible choices.

Finally grow $R$ with the remaining data fixed. The cap is
$R+O(1)$ and the graph contains $M(R)$ vertices in $H$.
The bound $M(j)-M(j-1)\le j+1$ by closed-neighbourhood
deletion and $M(R)=\Theta(R^2/\log R)$ give the ratio limit.
For strict inequality from below
use positive-cap gluing on the $2P$ copies of rank $s$, rank
$r$, rank $R$ and one extra unit. The $2P+2$ gluing bonuses
alone exceed the $m$ label vertices, and $|F|\le M(r)$.

## 6. Opposite outcomes at unbounded scales

There are infinitely many $r$ with
$$
             M(r)-M(r-1)>\tfrac74 M(r)/r .                         \tag{4}
$$
Otherwise multiplying $M(j)/M(j-1)\le(1-7/(4j))^{-1}$ from
some fixed point on gives $M(r)=O(r^{7/4})$, contrary to
Ramsey growth. The product estimate follows by taking logarithms
and summing the $O(1/j^2)$ remainders.

Take $F$ a Ramsey extremizer at such a sufficiently large $r$,
$m=\lfloor 3M(r)/(2r)\rfloor$. Then $\tau(F)\ge M(r)-M(r-1)>m$.
At depth $r+1$ every minimum chain has removed precisely $J$ and
$F$. Recalling just the first labels gives
$$
                    mr-M(r)\ge M(r)/2-r .
$$
This is a strict order gain and asymptotically at least
$(1/2-o(1))$ times the entire bill $m+M(r)$. In particular
neither freedom to choose a special minimum chain nor repeated
use of a deleted point is needed. In this example the label
count, horizon and packet parameter all grow.

In the other direction, for arbitrary $m$ use for $F$ a graph
from (2) with parameter $2m$. It has $\tau(F)\ge2m>m$.
Now $me\le |Y|/2$. Equations (1) and (3) rule out even an
order tie unless $Y$ is empty and $u=v=0$. Then every $p_x\le1$
and equality of order forces precisely the original graph.
This excludes any strict mark improvement within this construction
as well. The statement includes arbitrary exterior deletions and
arbitrary nonuniform multiplicities on the first cut.

**Limitation.** This is a separation of recovery methods on
minimum cuts. Proximity in order ratio alone does not imply
the exact prices at a least failure. The external component
$F$ can in particular have a cheaply removable boundary.
Also the edges from $W$ to the opposite neighbourhoods are
redundant. Erase them all and the label tips still support
every crossing edge. This removes marks without increasing rank.
Consequently the negative family cannot occur as a minimum-marked
first failure. The remaining question concerns packets occupying part of a
transversal or several layers, where the additional labels in
Section 1 can support the required exchanges.

[Checks](minimum_recall.py) exercise the minimum chains,
triangle support, reconstruction and loss arithmetic. The small routing model checks selected witnesses on a graph with
smaller parameters than the sufficient loss bounds of Section 3.
The unbounded construction and the Ramsey inputs are paper arguments.
