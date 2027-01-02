# Paying for a second row with exterior paths

The whole construction of [MovingColumns §6](MovingColumns.md),
for **every** base graph, admits a repair at the requested order
once the path interiors can serve as contacts. We do not need
to solve its vertex partition problem.

There is a general order test behind this. In a remainder with a
priced independent row, choose any independent second row off it.
Failure to gain order forces alternating paths **out** of the
paired region, with arbitrary projections of actual triangle
blockers. One near-maximum works for all choices of the pairing
after the second row has been fixed.

## 1. The two rows

Take a four-clique-free graph $B$ of safe cap at most $c$.
A safe set omits triangles and bare edges, with tips frozen
in $B$. Let
$$
 f(D)=c-\max\{|T|: T\text{ safe in }B,\ T\cap D=\varnothing\}.
$$
Fix an independent $I$ with $a=f(I)>0$. Take an independent
$X$ disjoint from $I$, with **arbitrary** edges between them.
Put $d=f(X)$. Install $a$ sites on $I$ and $d$ sites on $X$,
joining the two groups completely. All added edges are bare,
and a selection can use at most one group. Thus this gains
$a+d$ vertices at cap $c$. This elementary placement is also
a special case of [OverlapPlacement](OverlapPlacement.md).

In particular if $k=L(c)-|B|$ is the order allowance then
$d\le s=k-a$. At a smaller cap than the first failure use
$L(c)=M(c)$. For the following theorem, $k$ need not be known
in advance. A lower bound on $d$ gives an actual installation.

## 2. Exit price

Choose $U$ outside $I\cup X$ paired bijectively to $X$, writing
$u_x$ for the partner of $x$. For physical paths require
$u_x x\in E(B)$. Also match all but $b$ members of $I$ to
distinct members of $U$ along **bare** edges. Other contacts
are unrestricted. Write $W=V(B)-(I\cup X\cup U)$.

For each $x\in X$ take its blockers outside $I\cup X$.
These are singletons bare-adjacent to $x$ and opposite pairs
of triangles at $x$. Project each to any one of its points.
Make a directed graph with nodes $X\cup W$.

* Start at the nodes $x$ for which $u_x$ has an assigned
  $i\in I$.
* From $x$ draw an arc to $z\in W$ for a projection to $z$,
  or to $x'$ for a projection to $u_{x'}$. Loops may be ignored.
* End in $W$.

Let $p$ be the maximum number of vertex-disjoint directed paths
from starts to ends, with endpoints counted. Then
$$
                       \boxed{d\ge a-b-p.}                         \tag{1}
$$
In particular just a cut of size $p_0$ suffices to install
$a+\max(0,a-b-p_0)$ sites. The exit paths can be arbitrarily
long. If a paired edge is missing one can still use the
inequality with a formal pair, but not the physical path claim.

**Simultaneous form.** Choose any safe $T$ of size $c-d$
avoiding $X$. Restrict the starts to those assigned to points
in $J=T\cap I$, and use only blockers wholly inside $T-I$.
Even in this smaller graph there are at least $a-b-d$ disjoint
paths, for every projection. In particular when $d\le s$ we
get the bound $a-b-s$ in one selection of size at least $c-s$.
The selection may be fixed before choosing $U$, its pairing,
the assignment from $I$, and all projections. It may depend on $X$.

**Proof.** Put $j=|J|$. There are $r\ge j-b$ restricted starts.
Their partners are missing from $T$ by the bare assignments.
For any $D\subseteq X$, write $N_D$ for all projected points
of its actual blockers, counting physical vertices. Then
$$
                  |N_D|\ge |D|-j+a-d .                            \tag{2}
$$
Indeed remove $J$ and $N_D$ from $T$ and insert $D$. The
result avoids $I$ and is safe, since no forbidden clique can
use two members of $D$. Its size is at most $c-a$.

Delete a separating set $F\subseteq X\cup W$ in the restricted
graph and let $D$ be all surviving nodes reachable from surviving
starts, including the starts. No end is reachable. Every point
of $N_D$ is a selected partner of a node of $D\cup(F\cap X)$
or a deleted end. All $r$ start nodes belong to the displayed
union and none has a selected partner. Consequently
$$
                   |N_D|\le |D|+|F|-r .
$$
This bound also holds for a loop, since its partner is counted
inside $D$. By (2), $|F|\ge a-d-j+r\ge a-d-b$.
Vertex Menger proves the simultaneous form. The unrestricted
graph contains the restricted one when the same projections
are used, proving (1).

Each physical path starts at a selected $i$, passes through
its unselected assigned partner and that partner's $X$ vertex,
then alternates selected partners and unselected $X$ vertices,
ending at a selected point of $W$. All these paths are
physically vertex-disjoint. For a projected triangle the
other point is also in $T-I$ but need not be disjoint from
other paths. Only the paths themselves carry unit capacity.

## 3. A direct marked-hub use

In the original extremizer use [JointCutCredit](JointCutCredit.md)
with nonempty $Q$, preliminary deletion $Y$ and cut $A$.
Set $B=G-Y$, $c=C$, $k=|Y|+|A|-|Q|$. Take $I,X$ outside
the hub labels. In both prices restrict $T$ to avoid $A$,
still testing safety intrinsically in $B$. Take $U$ outside
$A$ and use only assignments from $I-A$ (count the rest in
$b$). Require $X$ disjoint from $A$ so that insertions in
(2) avoid the cut.

Then $a+d\le k$. Otherwise install the two groups after the
ordered construction with $A$ dropped from their rows. Ordered
returns preserve size and avoid the selected group's original
row, so the cap holds. All added edges from §1 are bare and
do not affect the threshold comparison. This contradicts the
order bound including its tie case. The proof of §2 now
applies with the restricted prices. In particular the paths
avoid $Y,A$, with all actual blockers in a single selection
of the original remainder. This uses no transfer of profile
optimality to a smaller-cap graph.

## 4. Repair of all the subdivision controls

Start with any simple $H$ on $I$, with $e$ edges and
$l=\alpha(H)$. Let $D$ replace every edge by a three-edge
path with private interiors. The control adds an independent
shore $Y$ of size $l-a_0$ complete to $I$ and asks for a net
gain of $a_0+t$ at cap $e+l$, where
$1\le t\le\min(a_0,l-a_0)$. Erase the whole shore $Y$.
It suffices to install $l+t$ sites on $D$.

Each component with $m$ original edges and independence $q$
in the base has cap $m+q$ in the subdivision. For a chosen set
$J$ of base points one can take exactly $m-e_H(J)$ interiors
at best, and dropping an endpoint per induced edge proves
$|J|-e_H(J)\le q$. The component's row of base points thus
has price $q$.

Orient its base edges to cover as many vertices by heads as
possible. In a tree orient away from one root. Otherwise direct
a cycle cyclically and extend outwards along a spanning forest
rooted at that cycle, then orient the remaining edges arbitrarily.
The number $b$ of uncovered points is one for a tree and zero
otherwise. Take $U$ to be the interiors next to heads, $X$
the interiors next to tails, paired on each path. Match
each covered base point to the interior next to it on one
incoming path. Here $W$ is empty, so (1) pays $q-b$ additional
sites besides the first $q$. Equivalently, deleting $X$
leaves isolated uncovered points and stars centred at covered
points, of total independence $m+b$.

For $q\ge2$ this gives a surplus of $q-b\ge\lceil q/2\rceil$.
For $q=1$ units pair the components arbitrarily. Use three
sites per pair. A single remaining unit just
gets its full site.

More precisely, for a pair of unit rows $I_1,I_2$ take one
site seeing $I_1$, one seeing $I_2$, and one seeing both.
Join the first two only. This is the two-label pentagon
construction of [ReturnSlots](ReturnSlots.md). All new edges
are bare. Selecting two sites misses both rows, and selecting
one misses at least one row, as required by the two component
prices.

Adding the surpluses yields at least $\lfloor l/2\rfloor$,
enough for $t$. The construction is triangle-free and the
cap follows by adding the component bounds. Thus even the
family with an unbounded disjoint-path requirement admits
the target gain on exactly the old opening, allowing contacts
outside $I$. The vertices of the erased shore can be reused
as sites. There is no need to find a partition of $I$.

## 5. Marked starts in the original graph

There is a direct version in **any** graph $G$ of order $L(c)$
at cap $c$. Use independent requests $A$ of size $a>0$
and a safe row $I$ outside $A$ testing all their blockers,
as in [CommonDeficit §5](CommonDeficit.md). Concretely
the blockers of $I$ are its induced isolates as singletons
and its internal edges as pairs. A selection passes $I$ if
it includes none. Require that passing $I$ allows all of $A$
to return to an originally safe selection outside $A$.
The proof only needs this semantic condition. For a single
marked request the entire link works with no restrictions
on its components.

Take any independent $X$ outside $A\cup I$. There is a
size-$c$ safe $T$ in $G$ avoiding $A\cup X$. Indeed replace
$A$ with $a$ sites on $I$ and one on $X$, joining the latter
to all the former. Edges between sites and contacts to $X$ are bare. The old part remains
originally safe, since all internal row edges already had tips
and no four-clique arises. A site on $I$ lets the old part
take $A$ instead of all selected sites. An excess is therefore
forced on the $X$ side, proving the assertion. In particular
we use frozen safety in $G$ even for an edge losing its last
tip on deleting $A$.

Pair $X$ with $U$ outside $A\cup I\cup X$ as in §2.
For each blocker $F$ of $I$ list partners $u\in U$ for
which $F\cup\{u\}$ contains an original forbidden clique.
For a pair these include its triangle tips in $U$, and a
bare contact to either endpoint also suffices. Write $N$
for the union of the lists on a subfamily. Use the defect
$$
 b=\max_{\mathcal F}
     \left(\tau(\mathcal F)-|N(\mathcal F)|\right),               \tag{3}
$$
where $\tau$ is the minimum number of points hitting every
member, and include the empty family. Any upper bound suffices.
It is enough to maximize over subfamilies active on subsets of
$I$ actually selected by size-$c$ witnesses avoiding $A,X$,
or even just over subfamilies active in the fixed $T$.

Let $J$ be **any** minimum cover of the blockers of $I$
contained in $T$, and $j=|J|$. Then $T-J$ can take $A$,
so $j\ge a$. For every projection of the active blockers
onto one of their points in $J$, match at least $j-b$
distinct projected points to distinct listed partners. To
prove this join each projected point to all partners listed
by its blocker. If a vertex cover takes $p$ projected points
and $q$ partners, the subfamily projected elsewhere lists
at most those $q$ partners. It can be hit by at most $q+b$
points by (3). Thus $j\le p+q+b$ and matching-cover duality
gives the claim. All matched partners are absent from $T$.

Use the corresponding $X$ nodes as starts. For the paths
project all actual blockers of $X$ inside $T-J$, allowing
**all** selected points outside $U\cup J$ as ends. For
$D\subseteq X$, deleting $J$ and its $D$-blocker projections
from $T$ and adding $D$ gives a safe selection passing $I$,
since $D$ is outside $I$. Hence it can also take $A$.
This is (2) with $d=0$. The separator proof now gives at
least $a-b$ disjoint paths. A selected end can be a remaining
point of $I$. In the physical reading of a start there is
one qualification. If a pair lists a partner via a bare
edge to just one endpoint, its projection to the other need
not be adjacent to that partner. To obtain actual paths with
arbitrary projections, use just common triangle tips for pairs
and bare neighbours for singleton blockers in (3). Then every
matched start is a physical edge, and the assertion holds for
every projection at both stages. Arbitrarily many blockers may
have the same tip. The defect prices that reuse before routing.

## 6. A limitation of bounding path length

Use the cycle on $u_1,x_1,u_2,x_2,\ldots,u_m,x_m,z$
in this order, $m\ge2$, and append a leaf $i$ at $u_1$.
Take $I=\{i\}$, $X=\{x_1,\ldots,x_m\}$ and pair by index.
The cap is $m+1$, by the cycle bound and the selection
$i,u_2,\ldots,u_m,z$. Thus $a=1$, $d=0$. Starting at
$x_1$ the only way to exit is through every successive node
to $z$. This remains true in the displayed selection.
Disjoint copies scale the required number of paths as well.
These controls show sharpness for the specified pairing,
not extremality at Ramsey order.

[Checks](exterior_paths.py) test the site gains, actual
path cuts and the marked start matching on small graphs.
The open problem is forcing a cheap cut or enough compatible
exterior replacements in an actual failure. An unrestricted
exit through additional contacts is not ruled out.
