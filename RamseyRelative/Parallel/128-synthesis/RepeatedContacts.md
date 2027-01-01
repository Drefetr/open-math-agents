# Repeated contacts and the price of individual mergers

Use one maximum-order graph $G$ at cap $C$ and delete any $k$ vertices.
Use $H$ from [QuotientReturns](QuotientReturns.md), retaining just the
original bare edges and the sides of triangles surviving deletion. All
tests below are in $H$. They apply more generally when its order is
$L(C)-k$ and its safe rank is at most $C$. Write $R(s,t)$ for the
ordinary two-colour Ramsey number and $M(t)=R(3,t+1)-1$.

There are two different issues. A valid common quotient need not have
simple contacts between classes. Individual contractions need not give
a valid common quotient at all. The second result below does not assume
the first setting.

## 1. A Ramsey bound for repeated contacts

Suppose a partition into independent classes gives a four-clique-free
quotient preserving bare edges. Allow arbitrary multiplicities. Inside
each class partition the labels further into groups so that no two
members of a group have a common neighbour in $H$. This choice can be
optimized independently in each class. A group of size $b$ has weight
$g(b)=M(b)-2b$. Ignore zero weights. Let $D$ join groups having at
least two edges of $H$ between them. These contacts necessarily form
a matching. Write $w$ for the resulting weights. Then
$$
 \boxed{\quad \alpha_w(D)\le k,\qquad
       \sum_i w_i\le R(4,k+1)-1,\qquad
       \sum_{j\in N_D(i)} w_j\le M(k).\quad}                        \tag{1}
$$
Here the first bound is the actual gain test. For **every** independent
set of groups, split all unchosen groups into singletons. Now at most
one edge joins any two final groups, even at the newly split groups by
the common-neighbour condition. Refining preserves the quotient tests
since the new quotient maps to the old one, taking bare contacts of
$H$ to edges bare in that old quotient. The simultaneous construction
recovers the selected weight. It cannot exceed the deletion budget.

The graph $D$ maps to the original quotient and is four-clique-free.
Blow up each vertex to an independent set of its weight, with complete
joins along edges. Its independence number is $\alpha_w(D)$ and each
neighbourhood is triangle-free. This proves the other bounds. More
precisely all vertices outside a closed neighbourhood of a whole fibre
have independence number at most $k-w_i$, giving
$$
             \sum_j w_j\le w_i+M(k)+R(4,k-w_i+1)-1 .
$$

In particular if all contacts between the initial classes are partial
matchings, take the entire classes as groups. Their **total** nonlinear
Ramsey gain is bounded by (1), without any bound on the number of
classes, contact multiplicity or $C$. In general a maximum matching of
pairs without a common neighbour within each independent class gives
disjoint groups of weight one. Removing at most $2(R(4,k+1)-1)$
endpoints in total leaves every two members of each class with a common
neighbour in the original $H$. This is a statement about the original
witnesses, which might themselves be removed.

### How much can be lost at double contacts?

Every four-clique-free $D$ occurs for pair classes. Take two disjoint
copies of $D$, grouping corresponding vertices. The quotient is $D$
and every quotient edge has a matching of size two above it. The
maximum gain in the **template test of QuotientReturns** is exactly
$\alpha(D)$, even allowing nonextremal templates on the prescribed pairs.

Indeed a positive gain requires five template vertices, hence a pentagon.
A triangle-free graph on five points of independence number two has all
degrees two, since neighbours are independent and non-neighbours of
a point must form a clique. Thus one site requests both labels and
two adjacent sites request one each. Across a double contact the first
site of one pentagon tips the internal edge of the other. Adjacent pairs
therefore cannot both gain. Conversely use pentagons on an independent
set and disjoint edges on the other pairs. This proves sharpness for
the stated test. For example using an extremal $D$ of independence at
most $k$ attains the Ramsey ceiling on the number of pair groups in
this abstract packing problem. It makes no assertion that the two
copies are within $k$ of maximum order.

## 2. Localizing the obstruction without a common quotient

Call a pair **eligible** if merging it alone with all other points
singletons passes the independence, quotient and one-edge conditions.
Thus the ends are nonadjacent with disjoint neighbourhoods. Their
combined neighbourhood is triangle-free, contains no bare edge and
each bare neighbour of either end is isolated there. All these
conditions follow by inspecting the contracted vertex and are also
sufficient.

Take any matching of eligible pairs. Let $P$ be its endpoints and
$J$ the graph on the pairs joining two when **any** edge goes between
them. Then
$$
                          \alpha(J)\le k.                            \tag{2}
$$
Indeed pairwise anticomplete pairs can be merged together. No clique
can use two merged vertices and no other quotient test changes.
Each pair gains one. This observation has a stronger consequence for
every surviving triangle, including ones far from the original deletion.

For **every** $uv\in E(H)$,
$$
               |P\cap N_H(u)\cap N_H(v)|\le R(4,k+1)-1.             \tag{3}
$$
To prove it, orient the pairs meeting the displayed set as $a_i,b_i$
with $a_i$ in the set. Both ends cannot occur. The $a_i$ are independent
by four-clique exclusion. No $b_i$ sees a different $a_j$, for then the
single merger at $i$ has $u,v,a_j$ forming a triangle in its neighbourhood.
Thus on these indices $J$ is exactly the graph of the $b_i$. It is
four-clique-free, proving (3) by (2). In particular if a large link
has many points tipping a fixed edge, the graph of eligible mergers
incident to those tips has a vertex cover of size at most
$2(R(4,k+1)-1)$, by taking endpoints of a maximal matching there.

For comparison, bare contacts have a bounded degree into $P$ too.
Put $h=R(4,k+1)$. At most $R(3,h)-1$ points of $P$ see any given
point $v$ by bare edges. Orient these ends as $a_i$. Now $b_i a_j$
is impossible because it would spoil isolation of the bare neighbour
$v$ in the merger at $i$. The $a_i$ lie in a triangle-free neighbourhood.
Among $R(3,h)$ of them take $h$ independent points and then $k+1$
indices independent on the other ends, contradicting (2).
Thus if the matching has $m$ pairs, at least
$$
 \left(\frac{m(m/k-1)}2-m(R(3,h)-1)\right)_+
$$
distinct **marked** edges go between pairs, for $k\ge1$. This follows
from the average-degree independent set bound on $J$ and summing bare
degrees on $P$. Each such edge has at most $h-1$ tips inside $P$ by (3).

## 3. A rectangular array at the density scale

There is a quantitative consequence without a multicolour Ramsey
threshold. Assume $k\ge1$, $m>0$, put $b=h-1$ and let $d$ be the
average marked degree inside $P$. By the preceding estimates
$$
                 d\ge (m/k-1)/2-(R(3,h)-1).
$$
Prescribe **any** one tip for each marked edge in $P$, writing it as
the colour of the edge. At each vertex $x$ each colour $w$ occurs
at most $b$ times, by applying (3) to $xw$. For positive integral $t$
put
$$
                 L=2m\left(\frac{(d-(t-1)b)_+}{2m}\right)^t .
$$
When $L>t^2 b$, there are $t$ rows and at least
$$
               \left\lceil\frac{L-t^2 b}{(t+1)(1+tb)}\right\rceil     \tag{4}
$$
columns in $P$, all crossing contacts marked and all their prescribed
tips distinct and outside the displayed rows and columns.

Indeed at a column $y$ of marked degree $d_y$ choose $t$ ordered
neighbours with distinct colours. After $j$ choices at most $jb$ edges
are excluded, including the chosen ones. Summing over columns and
applying convexity to $(d_y-(t-1)b)_+^t$ gives at least
$2m(d-(t-1)b)_+^t$ choices. Divide by at most $(2m)^t$ row lists.
One list has at least $L$ common columns with distinct colours within
each column. Remove columns using a row vertex as colour, at most
$t^2 b$ by the same bound at the rows. Give each column the resource
set consisting of itself and its $t$ colours. Each vertex occurs in at
most $1+tb$ sets. Greedy disjoint packing gives (4).

For fixed $k,t$ this gives $\Omega_{k,t}(m)$ columns as $m$ grows.
Even $t=\lfloor\log m/(2\log(8k))\rfloor$ gives
$\Omega_k(\sqrt m/\log^2 m)$ columns for fixed $k$ and sufficiently
large $m$, since $(d-(t-1)b)/(2m)\ge1/(8k)$ eventually.
When both dimensions exceed $b$ the two shores are independent,
since any internal edge has every opposite point as a tip, violating
(3). The colours need not be independent of one another.

## 4. Disjointness of the entire tip sets on an ordered list

For an arbitrary integer $t\ge2$, take $m$ at least the multicolour
Ramsey number with targets $k+1,4,4,2t,2t$. Label the two ends of each
pair $x_i,y_i$ in any order. Colour each index pair $i<j$ by absence
of a contact, or by one chosen contact of type $xx,yy,xy,yx$.
The first target is impossible by (2), the next two by four-clique
exclusion. After possibly swapping the names we have $2t$ ordered
indices with every $x_i y_j$ for $i<j$ present.

Take the first $t$ indices on the $x$ side and the last $t$ on the
$y$ side. Both sides are independent. For $i<j$ the contact $x_i y_j$ precludes both
$x_i x_j$ and $y_i y_j$ by disjointness of the neighbourhoods in each
pair. Every crossing edge is marked. For $i<j$ with an intermediate
index $l$, both ends lie in the merged neighbourhood at $l$, which
has no bare edge. For consecutive indices choose a later $s>j$
if available. In the merger at $j$, the neighbour $x_i$ sees
$y_s$ there, so $x_i y_j$ cannot be bare. If there is no later index
use an earlier one and the merger at $i$.

In fact **all forward edges on the $2t$ indices have pairwise disjoint
tip sets**. A tip of $x_i y_j$ cannot see either endpoint of any strictly
intermediate pair, as this would put the entire triangle in that pair's
merged neighbourhood. A common tip on two forward edges with the same
start or end is therefore impossible. For different starts $i<l$,
a common tip on $x_i y_j$ and $x_l y_s$ would also tip $x_i y_s$,
contradicting the intermediate restriction at $l$. No tip is a listed
endpoint by independence of the two shores.

Consequently the displayed complete bipartite graph has $t^2$
distinct exterior witnesses, and the whole ordered list uses at least
$\binom{2t}{2}$ of them. This extraction is symbolic and the Ramsey
threshold is large. It supplies no contradiction at unbounded order.

## 5. Scope

The [checks](repeated_contacts.py) exercise the exact loss on two
copies, the independent packing and the ordered obstruction. The
latter can really occur locally. Take only the forward edges on ordered
pairs and give each its own private triangular tip. Each individual
merger is legal. Its combined neighbourhood consists of earlier $x$
points, later $y$ points and private tips incident with the given index.
It has no triangle and no bare contacts. Yet two interior mergers can
produce a four-clique with an earlier $x$ point and a later $y$ point.
This prevents substituting individual legality for common legality.
These controls do not satisfy the first-failure order hypothesis.
