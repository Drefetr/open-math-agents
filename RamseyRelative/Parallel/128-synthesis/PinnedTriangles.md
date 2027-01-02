# A common separator for deleted triangle tips

The deletion in [ScheduledTriangles](ScheduledTriangles.md) pays for
triangles inside the deleted block. Here two deleted points can pay
even at arbitrarily large distance, with **no lost edge supports**
in the surviving graph. The price is the cost of breaking all
inconsistent triangle constraints simultaneously. In particular
the paths certifying it need not be chosen in advance.

## 1. The deletion theorem

Let $G$ be four-clique-free of maximum order $n=L(C)$ at safe cap
$C$. Safe sets exclude triangles and edges without tips. Put
$H=G-Z$, $|Z|<k\le C$, $r=C-k+1$ and $m=C-|Z|$.
Fix any nonnegative weights $w$ on $H$, with total $W$. Write
$l_j$ for any lower bound on the weight of **every** intrinsic
safe $j$-set of $H$. For instance on a region with unit weights
one may subtract from $j$ an upper bound for the safe rank of its
complement with witnesses frozen in $H$.

For $D\subseteq V(H)$, impose the following colouring problem on
$H-X$, where $X$ is a set of exceptions, allowed to meet $D$.

* Every triangle must see each of three colours once.
* All points of $D-X$ have colour zero.
* Colour two is independent. Every edge bare in $H$ must have
  an endpoint in $X$.
* Every edge bare in $H-D$ with both ends outside $X$ must
  have a colour-zero endpoint, since $Q$ is intrinsically safe there.

The two bare-edge tests use different graphs, both before deleting
$X$. Crucially the triangles being coloured include those
through deleted points. Define $p_w(D)$ as the minimum $w(X)$
permitting such a colouring. The graph need not be properly
three-coloured on edges outside the remaining triangles.

**If $H-D$ has intrinsic safe rank at least $r$, then**
$$
                 p_w(D)\le 2W-l_r-2l_m.                         \tag{1}
$$
At a least failure $n>M(C)$, where $M(i)$ is the triangle-free
Ramsey order at independence at most $i$, this holds simultaneously
for **every** $|D|\le b=n-M(C-k)-1-|Z|$. Thus a violation forces a
smaller-cap reduction or a successful insertion. If $|Z|+|D|<M(k)$,
a rank drop also gives a strict order gain by disjoint union with
a triangle-free cap-$k$ extremizer. No mark tie-break is used.

**Proof.** Take a safe $r$-set $Q$ of $H-D$. It is safe in $H$.
Starting at $H$, add $|Z|+1$ independent vertices adjacent precisely
to $Q$. No four-clique forms and no bare edge of $H$ gains a tip.
Order increases, so a safe excess must use a new vertex, leaving
at least $m$ old points. Keep $m$ as $F$. The intersection
$Q\cap F$ is independent by the triangle constraint at that new
vertex. Restart at $H$ and do the same on row $Q\cap F$. These
contacts are bare, so the resulting $m$-set $S$ misses $Q\cap F$.
Both $F,S$ are safe in $H$.

No point occurs three times. Take $X$ to consist of those occurring
less than twice. Its cost is at most
$\sum_v w_v(2-1_Q(v)-1_F(v)-1_S(v))\le 2W-l_r-2l_m$.
On the remainder colour by the unique omitted set in order
$Q,F,S$. Each triangle misses each set at least once, so is
rainbow. Two points each used twice occur together somewhere,
excluding bare edges. Colour two is $Q\cap F$ on the remainder.
All surviving pins in $D$ miss $Q$, as does at least one endpoint
of every edge bare after deleting $D$. This proves (1).

For the probability weights in [SurvivorTraces](SurvivorTraces.md)
one can take $l_r=l_m=t$ since $m\ge r$, giving price $2-3t$.
The statement also applies without optimizing weights. In the
other direction, if there is a fixed collection of obstructions
with a large transversal, one may optimize weights on their
physical vertices together with the two lower bounds.

## 2. Propagation and the shared bill

In $H-X$ join two tips whenever they support the same edge
there. Each link requires all four points, including the two
ends of that edge. Identifying the connected components of this
graph preserves the rainbow constraint, since the two tips must
have the same colour. Thus the components reached from $D-X$
must together contain at most one corner per remaining triangle.
One can iterate the following stronger rule. Whenever two corners
of a triangle are known to have distinct colours, force its third
colour. Equivalently start all domains at three colours, fix the
pins, and repeatedly drop any value having no rainbow completion
on some incident triangle. An empty domain certifies failure.
Neither local consistency nor tip connectivity is asserted sufficient.

In particular make a record of two paths of tip identifications
starting at pins, ending at distinct corners of a common triangle.
Allow paths of length zero. Its support consists of **all** the
points on the two paths, their witnessing edge ends, and the final
triangle. Even the pins are charged. For any collection of records
on the same $D$, (1) bounds their minimum weighted transversal.
Any masses on the records with load at most $w_v$ at each physical
point therefore sum to at most $2W-l_r-2l_m$. Count a repeated
vertex only once within a record. This handles branching and
arbitrary reuse of a tip or witnessing edge. Integrally, after
paying once for $X$, all remaining records must disappear, even
those found by rerouting afterwards.

A second record uses an edge $uv$ with a nonempty set of tips
$B=N_H(u)\cap N_H(v)$. If $B\subseteq D$, then for **every**
$x\in B$ the triangle $uvx$ must meet $X$. Indeed if an endpoint
is also deleted we have two pins. Otherwise $uv$ is now bare
and requires a zero endpoint, conflicting with $x$. Here the
activation cost is all of $B$ but the charged support is just
$\{u,v,x\}$. In particular *private* tips cost only one pin.
One common transversal must hit both kinds of records.

A useful consequence applies to *many possible deletions*.
Fix a pool $P$ of $p\ge b\ge2$ pins. Pack records using any two
distinct pins in $P$ as starts, without any restriction on the
number of other pool points in a record. For a uniform $b$-subset
of $P$, both starts occur with probability $b(b-1)/(p(p-1))$.
The witnessing interiors remain usable even if deleted, because
the colouring is in $H-X$. Hence at a least failure
$$
 \frac{b(b-1)}{p(p-1)}\sum_R \lambda_R\le 2W-l_r-2l_m.            \tag{2}
$$
More generally let each record have a required pin set $B_R$
contained in $P$, using either kind above. With joint load bounds
the left side becomes
$$
       \sum_R \lambda_R
            \binom{b}{|B_R|}/\binom{p}{|B_R|}.
$$
For example take the packing of mass at least $2t-1$ from
[ScheduledTriangles](ScheduledTriangles.md) for probability weights
when $t>1/2$. Use its triangles as supports. For each triangle
with a private tip use that one pin, otherwise use two corners
(two zero-length paths). Take $P$ to be their vertex union, and
let $u$ be mass with private tips. With $z=\min(b,p)$ this gives
$$
 2-3t\ge \frac{z}{p}u+
      \frac{z(z-1)}{p(p-1)}(2t-1-u)_+.
$$
In particular if $u$ tends to $1/3$ and $t$ to $2/3$ at
optimality, $p\le r/t$ implies a loss at least
$(2/9-o(1))b/r$ in $2-3t$ even without grouping. Here $p>b$
eventually since the left side tends to zero.

For two-pin records one may instead select the heaviest induced subgraph of the
weighted graph of start pairs. No distributional independence
between paths is needed.

### A signed check on a chain

For one path $x_0,\ldots,x_j$ with supporting edges $e_i$ for
steps $x_{i-1},x_i$, put $a(T)=2-|Q\cap T|$ for triangles in
$H$. Then
$$
 \sum_{i=1}^j (a(e_i+x_{i-1})-a(e_i+x_i))
                  =1_Q(x_j)-1_Q(x_0).
$$
Here $+$ adjoins a vertex. For two paths as above add the final
triangle deficit. With both starts deleted the result is at least
one, since only the third terminal corner can contribute a
remaining negative indicator. Negative terms are genuine
nonnegative deficits being subtracted. Discarding those terms
gives a certificate on positive triangles alone. The transversal
argument also handles repeated vertices without paying their
multiplicity. A block test counting only triangles in $D$ sees
nothing when the two starts are distant.

## 3. An unbounded-distance funded control

Take $j\ge1$ and $3j+3$ positions numbered $0$ through $3j+2$.
Replace each by two independent twins, joining all pairs across
positions at distance one or two. Triangles use exactly three
consecutive positions. This graph is four-clique-free. Delete
one twin at each extreme. The pins are at distance
$\lceil(3j+2)/2\rceil$, and every surviving edge still has a tip.
There is no triangle or edge in the deleted block.

In one copy the safe cap is $4(j+1)$. Partition into triples of
consecutive positions and use the two disjoint strand triangles
in each triple for the upper bound. Omitting one residue class
modulo three attains it. In the strand containing both pins,
propagate from position zero to $3j$ by steps of three using
the intervening two positions as the shared edge. The last triple
contains the other pin. Consequently one of the partition
triangles in that strand must lose at least one of its two places.
Indeed the positive terms in the signed check are exactly those
partition triangles. So rank drops by at least one, and omitting
residue zero and then the other pin attains this drop.

For $k$ copies, take $Z$ empty, $C=4k(j+1)$ and all $2k$ pins.
The common separator costs exactly $k$ in unit weights. The paths
are disjoint, and removing the right pin of each copy permits
the residue colouring. With $r=C-k+1$ the right side of (1)
is $k-1$ using $l_i=i$. Thus even a one-unit violation suffices.
Here the direct strand proof verifies the reduction independently
of maximum-order assumptions. Replacing the deletions by a
cap-$k$ triangle-free graph gives gain at least $\lfloor k/2\rfloor$
using pentagons and possibly one edge. This family lies below
first-failure order. Its purpose is to distinguish propagation
from deleting local triangle blocks on the **same opening**.

## 4. What remains

The colouring uses the simultaneous three-set construction of
[ScheduledTriangles](ScheduledTriangles.md). It extracts a
separator forced by every affordable set of pins. It does not
guarantee a high-price choice of pins in an extremal graph.
A disjoint triangle family has no identification edges but is
charged by private tips. The hard case can have multiple tips,
with a cheap common set intercepting many conflicting paths.
A proof still needs to force an unaffordable separator or handle
these alternatives using Ramsey order.

[Checks](pinned_triangles.py) verify the colouring extraction,
physical load accounting and the funded construction.
