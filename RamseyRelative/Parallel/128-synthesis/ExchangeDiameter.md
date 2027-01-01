# Diameter after an edge erasure and the full set of replacements

At the least failing cap use a maximum-order graph, minimizing
marks and then bare edges. **After deleting any one edge the
diameter is at most five.** For a bare edge look at every bare
contact that can replace it, including the original edge.
If the erasure leaves diameter above three these replacements
form a bipartite graph. At diameter five they form a single
star, apart from isolated vertices. The distant pair testing
the replacements need not be the erased edge.

When a replacement fails the distance test, gluing in that
graph gains order at the original cap. This works even
when the original diameter is three, as in §6. No secondary
degree tie is needed.

## 1. Recovering all exchanges from one intersection

Write $G$ for the [maximum-order choice](DistanceRecovery.md)
at the least failure $C$, so $n=L(C)>M(C)$ with $M$ the
triangle-free order function. Safety excludes triangles and
bare edges in the graph under consideration. Fix a bare
edge $e$ and let $H=G-e$. By minimality of the bare count,
$H$ has safe rank $C+1$: any excess contains both ends of
$e$ and dropping one repairs it. Let
$$
 K=\bigcap\{S:S\text{ safe in }H,\ |S|=C+1\}.
$$
Put an edge $ab$ of $R$ on $K$ precisely when $d_H(a,b)\ge3$,
allowing infinite distances. Thus $e\in R$. This is exactly
the family of single bare replacements at cap $C$. Indeed
such an addition kills precisely the excess sets containing
both ends, and distance at least three is exactly the condition
for the added edge to be bare. In particular this test also
includes contacts that become available only after the erasure.

Every $H+ab$ for $ab\in R$ has the same order and the same
numbers of marks and bare edges as $G$. Its erasure of $ab$
returns to the identical $H$. All these graphs have diameter
at most three. Recall the [gluing proof](DistanceRecovery.md):
at distance at least four join the two vertices and add a
point seeing their two old neighbourhoods. Those links are
disjoint and anticomplete, with all internal edges supported.
An excess would use the new point and could replace it by
a missing endpoint, impossible. In particular any replacement
failing the diameter test yields an actual order gain.

## 2. Two local facts at every replacement

Every vertex has degree at least three. Deleting its closed
neighbourhood leaves rank at most $C-1$ since the vertex can
return. Smaller-cap comparison gives
$$
               1+\deg(x)\ \ge\ L(C)-M(C-1)\ \ge\ 4 .
$$
Here $C\ge2$ since a triangle or a nonedge permits a safe
pair, and $M(C)\ge M(C-1)+3$. For the latter inequality
take a triangle-free extremizer of cap $C-1$ and a disjoint
edge, join a vertex in the former to one endpoint in the
latter, and add a point seeing both old neighbourhoods.
The same gluing proof applies.

At any marked vertex the induced neighbourhood cannot be
bipartite. Otherwise replace its contacts by just one
independent shore and all old isolates of the link. All new
contacts are bare and no marks are created. An excess using
the vertex avoids its original bare neighbours and cannot
contain a link edge. Its remainder was originally safe, so
it was originally safe in full. This contradicts minimum
marks.

Consequently after removing a bare edge, either endpoint's
remaining neighbourhood contains a nonadjacent pair. An
unmarked endpoint has at least two remaining neighbours and
a marked endpoint loses just an isolate of its link. Also
**no** full neighbourhood has a universal vertex: a link is
triangle-free by four-clique exclusion, so such a link would
be a star, and degree at least three excludes the edgeless case.

## 3. A simultaneous metric constraint

Fix any $p,q$ at distance at least four in $H$. For **each**
$ab\in R$ we can orient it so that
$$
                   d_H(p,a)+d_H(b,q)\le2.                        \tag{1}
$$
A shortest path in $H+ab$ must use $ab$. Conversely (1)
suffices for this pair. Thus testing every distant pair
against every replacement is exact for the diameter condition.

Put $A=N_H[p]$, $B=N_H[q]$, two disjoint sets.
Every replacement not incident to $p,q$ crosses from $A$
to $B$. Those incident to $p$ can also go to a point outside
both sets within distance two of $q$, and symmetrically at
$q$. No outside vertex can have both types of edge: an edge
to $q$ requires distance at least three from $q$. Thus $R$
is bipartite with the outside nonisolates attached as leaves.
In particular **an odd cycle of replacements forces diameter
at most three already in $H$**.

For example if $e=pq$ lies on no four-cycle in $G$, then
$d_H(p,q)\ge4$ since $e$ is bare. Each disjoint replacement
$ab$ requires edges $pa,bq$ after orienting it. Both are
marked because $p,a,b,q$ lie together in every excess of $H$.
Every tip of either edge lies outside every such excess.
Thus if one endpoint is unmarked all replacements meet $e$.

## 4. The diameter bound and the star

Suppose now $d_H(p,q)\ge5$. First, **every replacement
meets the pair**. Otherwise orient it $ab$ with $a$ adjacent
to $p$ and $b$ adjacent to $q$. For every $r\in N_H(p)$
we have $d_H(r,q)\ge4$. Its short route to $q$ must use
$ab$ in this direction since $d_H(a,q)\ge4$. Thus
$d_H(r,a)\le1$. This makes $a$ universal on the full
neighbourhood of $p$ in $H+ab$, contradicting §2.

For a replacement $pb$ with $b\ne q$, take any $r\in N_H(p)$.
Again $d_H(r,q)\ge4$. A short route must go through $p,b$
in that order and hence $b$ is adjacent to $q$. Symmetrically
a replacement $qa$ other than $pq$ requires $a$ adjacent
to $p$. The two types cannot coexist: $a,b\in K$ would
have distance at least three, giving a disjoint replacement.
This proves the star assertion. If there are at least two
replacements, their common centre therefore belongs to **every**
pair at distance at least five. When $p,q\in K$, every
other core point is adjacent to the same one of $p,q$:
it is at distance at least three from at least one end,
so the preceding classification applies. In particular
if $e=pq$, these other core points form an independent set
by safety of $K$, all joined to that end by marked edges.

It remains to exclude distance at least six. Disconnection
is impossible: if $H$ disconnects then removing an endpoint
of $e$ from $G$ disconnects it with both sides of size at
least two by the degree bound. The two-pair argument below
applies to those sides (each has a nonadjacent pair, since
a clique component after one vertex deletion would have to
be a triangle complete to the deleted vertex by minimum
degree, giving a four-clique).

On a shortest $p,q$ path of length at least six take $r$
two steps from $p$. A replacement $pb$ with $b\ne q$
would still leave $d(r,q)\ge4$, since the route to $q$
using $p,b$ costs at least $2+1+1$. By symmetry the only
possibility is $pq=e$. Now in $G-p$ the sets $N_H(p)$
and $N_H(q)$ have all cross distances at least four.
Each contains a nonadjacent pair by §2. Pair them across
and apply the gluing operation twice. The first operation
cannot shorten the other pair below distance four: neither
of its endpoints sees either of the first two endpoints,
so a route using the new edge or point is too long. This
gains two vertices after deleting one, a contradiction.
This is the slack-one argument of [DistanceRecovery](DistanceRecovery.md).

Finally a marked edge can be bypassed in two steps via its
tip. Its erasure increases diameter by at most one from
three. This proves the claimed bound for all edges.

## 5. A second test at distance five

Suppose specifically that $e=pq$ and $d_H(p,q)=5$. Put
$B=G-p$. Every $x\in N_H(p)$ has distance at least four
from $q$ in $B$. Glue $x,q$ there. This restores full
order at cap $C$, so the result has diameter at most three.
Consequently
$$
                  d_{G-p}(x,x')\le2\qquad(x,x'\in N_H(p)).        \tag{2}
$$
Indeed otherwise $x'$ would remain at distance at least four
from $q$. A route through the added edge costs at least
$d_B(x',x)+1$. A route through the new vertex needs two
steps from that vertex to $q$, and $x'$ does not see it.
The same argument works for any two partners at distance
at least four from one fixed point after one vertex deletion.

Write $g_D(v)$ for marked degree in $D$, $m(D)$ for the
number of marks and $\ell_p=m(G)-m(B)$. The same installation
also gives, for **each** $x\in N_H(p)$,
$$
                   \ell_p\le g_B(x)+g_B(q).                       \tag{3}
$$
The new edge is bare. In each of the disjoint anticomplete
links precisely the nonisolates contribute marked contacts to
the new point. No old bare pair gains support, so the formula
follows from minimum marks. At equality minimum bare count
also gives
$$
                   \deg_G(p)\le1+\deg_B(x)+\deg_B(q).
$$
All these conclusions hold with the ends reversed.
For example if $p$ is marked and $q$ unmarked, every remaining
neighbour of $p$ must be marked even after deleting $p$, with
marked degree at least $\ell_p\ge g_G(p)$. Every
marked neighbour $x$ of $p$ then has $g_G(x)>g_G(p)$,
since $xp$ itself was lost. Thus a vertex of maximum
positive marked degree cannot have a bare edge to an
unmarked vertex with this erasure distance.

## 6. A tie that exposes an order gain

Take the independent blow-up of a seven-cycle, in order
$0,\ldots,6$, with weights
$$
                        (1,t,t,1,t,t,1),\qquad t\ge2.
$$
It has diameter three and minimum degree $t+1$. Erase the
edge $06$. On the remaining path the unique maximum takes
all of $0,2,4,6$, of size $2t+2$. Indeed the two adjacent
pairs of heavy classes contribute at most $t$ each. Taking
all three light classes would exclude every heavy class.
To take two light classes and both heavy contributions,
the light classes must be $0,6$ and the heavy ones $2,4$.
Hence the original cap is $2t+1$.

Replace $06$ by the edge from $0$ to any single point of
class $4$. It is bare and hits the unique excess. Even
after this replacement every point of class $2$ is at
distance four from $6$. Gluing one such pair now gains a
vertex at unchanged cap. The example tests the exchange
and the distance step, without claiming extremal order or
minimality of all bare contacts.

[Checks](exchange_diameter.py) test the geometry, exact
replacement criterion and physical two-step construction.
The proof leaves erasures with concentrated common witnesses
and short surviving distances open.
