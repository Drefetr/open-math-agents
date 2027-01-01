# Eliminating pairs by adding exterior contacts

[RepeatedOwners §3](RepeatedOwners.md) compares an installation
with deleting the union of the rows of an independent set of sites.
Here we can keep **all** those rows' exterior vertices when the
new contacts pass a triangle test. The returned sites may vary
with the entire surviving selection. A path through arbitrarily
many pairs can be essential even for the rank bound.

## 1. One graph for all the returns

Let $G$ be four-clique-free of order $n$ and safe rank $C$.
Safe sets avoid bare edges (edges in no triangle) and triangles.
Take $2d$ points $W$ paired arbitrarily, $1\le d\le C$, with
mate involution $x\mapsto\bar x$. Write $U=V(G)-W$.

Make an auxiliary graph $K$ with $K[U]=G[U]$. Include the pairs,
all original bare edges meeting $W$, and for each original triangle
meeting $W$ choose at least one of its edges meeting $W$. Keep
those chosen edges. Extra constraints are allowed. In particular
$K=G$ works for any actual matching. For a matched triangle edge
itself there is no need to keep the two spokes on account of that
triangle. Only the output below needs to be four-clique-free.

Require an independent choice in $K[W]$ of one point per pair.
If none exists, stop this particular test. For $S\subseteq U$ ask
only that the choice also avoid $N_K(S)\cap W$. Define

* $D$ to consist of points impossible alone,
* $F$ on $U-D$ to consist of pairs impossible together.

These tests ignore edges internal to $S$. Then a choice exists
**exactly** when $S$ avoids $D$ and contains no edge of $F$.

Indeed draw implications $x\to\bar y$ and $y\to\bar x$ for
each internal edge $xy$. A point $z$ starts every literal
$\bar x$ for $zx\in K$, $x\in W$. If the joint forward closure
contains no complementary pair, set the closure true and its mates
false, keeping any base solution on untouched pairs. No implication
leaves the true closure, and by contraposition none enters the
false closure from outside it. Conversely opposite reached literals
certify failure. Reversing and complementing the second path gives
a single path
$$
    \bar x\leadsto y,\qquad zx,z'y\in K,\quad x,y\in W
$$
from two sources, possibly $z=z'$. This proves the test including
zero-step paths. It also supplies an odd walk from $z$ to $z'$,
with all internal points in $W$. Start with $z,x,\bar x$, expand
each implication into an edge followed by a pair, then append $z'$.

Form $J=G[U-D]\cup F$. List every triangle of $J$ containing an
edge of $F$, **including pins already present in the old graph**.
Write $\tau$ for the minimum number of vertices hitting that list.
With $Z$ any hitting set, the actual output is
$$
                  J-Z,\qquad s(J-Z)\le C-d.                     \tag{1}
$$
All surviving pins are bare. Every new edge is a pin, so there
is no new triangle or four-clique, and no originally bare edge
has gained support. An intrinsically safe selection is originally
safe on the exterior and admits a joint choice. No original
forbidden clique touching $W$ survives in the union, by the
constraints of $K$. This proves (1). After $D$, the price $\tau$
is exact for making every surviving pin bare by vertex deletion
with these exterior edges fixed. Other outputs may do better.

## 2. A Ramsey obstruction on the original vertices

At the first cap of failure let $M(c)$ be maximum triangle-free
order at independence at most $c$, $M(0)=0$, $n>M(C)$ and
$\ell=n-M(C)$. For **every** system above with feasible base,
smaller-cap comparison gives
$$
 |D|+\tau\ \ge\ L:=\ell+\Delta_d(C)-2d,\qquad
 \Delta_d(C)=M(C)-M(C-d).                                      \tag{2}
$$
Thus a bill $2d+|D|+|Z|\le\Delta_d(C)$ suffices even at excess
one. The price uses neither minimum markedness nor maximum order.

Suppose $K[W]$ is bipartite, so the base is feasible by taking
one shore. There are at least
$$
              |D|+\left\lceil (L-|D|)_+/3\right\rceil
$$
simple odd cycles of $K$ meeting $W$, each with **one to three**
vertices outside $W$, with pairwise disjoint nonempty exterior
parts. Indeed take the singleton walks and a maximal collection
of disjoint listed triangles. Their union of triangle vertices
covers the list. In each triangle expand every pin by its odd
walk. The resulting closed walk is odd, and its edge set contains
a simple odd cycle by splitting at repetitions. At most two
exterior edges occur, ruling out a purely exterior cycle, and
bipartiteness rules out a purely internal one. This argument also
works for the singleton walks. No disjointness inside $W$ is claimed.

In particular for an actual matching with bipartite induced endpoint
graph take $K=G$. Any common exterior deletion hitting all such odd
cycles costs at least $L$, since it must remove $D$ and hit every
listed triangle. If no endpoint belongs to an original triangle,
the cycles have lengths between five and $2d+3$. At $d=1$ they
are pentagons. At arbitrary $d$ the packing has size at least
$(\ell+M(d)-2d)/3$ by disjoint union. This is a simultaneous
obstruction even when all the individual rows are expensive.
For auxiliary edges outside $G$ the cycles are only in $K$.

## 3. Separating the row test and the depth of propagation

Take the path $u_1,v_1,\ldots,u_d,v_d$ paired consecutively.
Give each site its own disjoint complete bipartite module. Join
the site to the whole row of size $r\ge2$ on one side, with
no other site contacts to that module. Call the module tight if
its opposite side has size $r-1$, slack if it has size $r+1$.
Write $A_i,B_i$ for the rows of $u_i,v_i$ and $a$ for the sum
of the larger side sizes. The graph is bipartite. With $K=G$,
$D$ is empty and the pins are precisely
$$
                     A_i\times B_j,\qquad i\le j .
$$
An independent full choice is a prefix of $u$'s followed by
$v$'s. A hit on $A_i$ requires the prefix to end before $i$,
and a hit on $B_j$ requires it to include $j$. All pins are bare
after completion, since all $A$ rows can take one colour and all
$B$ rows the other.

* With all modules tight the input rank is $a$. Each selected
  site costs one in its own module. The output rank is $a-d$,
  since each diagonal forces one module off its larger side and
  avoiding all $A$ rows attains equality. Deleting the sites
  alone loses no rank.
* With only $A_1,B_d$ tight, the input rank is $a+d-1$.
  A full choice costs at least one, and the all-$u$ choice
  attains the bound. Completion has rank $a-1$, attained by
  sacrificing just $A_1$ and taking all slack opposite sides.
  Omitting the entire $A_1\times B_d$ rectangle leaves rank $a$,
  even with every other pin. The forcing path needs all $d$
  pairs. A bounded propagation cutoff can therefore invalidate (1).

Both examples can have every nonempty independent set of sites
fail the row-union price of RepeatedOwners while the cost $2d$
passes. For arbitrary fixed $d$ and large $N$ put
$r=\lfloor N/(d\sqrt{\log N})\rfloor$. Choose $C\in[N,2N]$
with $\Delta_d(C)<r$. Indeed the sum of those jumps is at most
$dM(2N)=O(dN^2/\log N)$. To see the scale directly, in a
triangle-free graph of independence at most $b$ take a uniform
independent set $I$. At each vertex $v$ condition outside its
closed neighbourhood. If $t$ neighbours remain available then
the conditional means of $1_{v\in I}$ and $|N(v)\cap I|$ are
$1/(1+2^t)$ and $t2^{t-1}/(1+2^t)$, respectively. The first
times $b$ plus the second is $\Omega(\log b)$, splitting at
$t=(\log_2 b)/2$. Summing and averaging gives at most $2b^2$
since degrees are at most $b$. This proves the bound.
Pad by a disjoint triangle-free extremizer at the remaining cap,
which is positive as the modules and sites use $o(N)$ cap.
Every nonempty site set sees at least $r>\Delta_d(C)$ exterior
points, whereas $2d\le M(d)\le\Delta_d(C)$. This separates the
two tests only. The examples are below first-failure order and
do not exclude other cheap deletions.

## 4. Random pairings of credited labels

Use a cleared graph $H$ from [PacketBlocks](PacketBlocks.md)
at loss $k$, with $2d$ independent labels $I$ and
$$
       |S|+q|S\cap I|\le C-a
$$
for every safe set of $H$. Write $g=(1+q)d$, $1\le a+g\le C$.
Pair the labels **virtually** and give each a fixed exterior row
covering all its bare neighbours and at least one endpoint of
every edge in its link. Full neighbourhoods suffice. There are
no internal implications between pairs. A label pair with rows
$A,B$ makes $A\cap B$ impossible and pins all distinct pairs
across $A,B$. By (1) we can return $d$ labels, now worth $g$.
The output loses $k+2d+|D|+\tau$ at depth $a+g$.

Here is a physical charge formula independent of the sampled
pairing. On the exterior record every possible singleton with
its generating label pair. Record each possible triangle with
one to three sides supplied by label pairs, all remaining sides
old, allowing supplied sides to be old too. Keep only records
whose distinct suppliers form a partial matching $Q$. Assign each
record to one of its physical vertices. At $v$ keep the distinct
inclusion-minimal supplier sets $\mathcal Q_v$ assigned there.
Delete $v$ once if any of these occurs. This covers every actual
obstruction, even though some recorded triangles disappear with
the singletons. For a uniform perfect matching put
$$
 p(Q)=\prod_{i=0}^{|Q|-1}(2d-2i-1)^{-1}
$$
for compatible $Q$, zero otherwise, by exposing prescribed pairs
successively. For a uniform pairing across two fixed halves use
$1/(d)_{|Q|}$ instead for compatible crossing matchings, zero
otherwise, with falling factorial notation. Either distribution
gives a strict reduction if
$$
 k+2d+\sum_v\min\left(1,\sum_{Q\in\mathcal Q_v}p(Q)\right)
                       <\Delta_{a+g}(C).                       \tag{3}
$$
This follows by the union bound and averaging. The exact summand
is available by inclusion-exclusion over nonempty subfamilies,
applying $p$ to their union with alternating signs starting positive.
Unlike row separation, even adjacent exterior rows are permitted
when their completion remains bare.

### A fixed opening where every separated grouping loses

Take $q\ge0,d\ge1$ with $M(g)>3g$, possible for all sufficiently
large $g$ by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279).
Choose $r>2gM(2g)+g$. Take two disjoint copies of $K_{r,r-g}$
and in each add $d$ labels adjacent just to the larger shore.
Their combined rank is $2r$. A selection using $j>0$ labels
in a copy has size at most $r-g+j\le r-qj$ there.

Choose $C$ sufficiently large with $\Delta_1(C)=o(C)$ along
the averaging sequence in §3. Put $k=\Delta_1(C)+3g-2d$.
Add a disjoint $K_{k,k-1}$ and pad with a triangle-free
extremizer at cap $C-2r-k$. Return one seed on the larger shore
of $K_{k,k-1}$ by deleting it and its neighbours. This is the
actual opening of loss $k$ with $a=1$ and the displayed credits.

At these credits a separated group using at most one label
per copy has size at most two. Since $M(2)=5$, total group
gain above the $2g$ tickets is at most $g$. Thus even with
no extra deletion the PacketBlocks bill is at least
$k-(2g-2d)-g=\Delta_1(C)$. A group repeating a copy requires
deleting its whole larger shore, costing $r$, more than even
the crude upper bound $2gM(2g)$ on total group gains.
Discarding tickets cannot improve these bounds.

Instead pair across the two copies. Every pairing completes
exactly the biclique between the larger shores. It is bare,
and no singleton or triangle charge occurs for that distribution.
Now
$$
       k+2d=\Delta_1(C)+3g
         <\Delta_1(C)+M(g)\le\Delta_{1+g}(C).
$$
The output has rank exactly $C-1-g$ since one larger shore
must be missed and the other can be taken with the opposite
smaller shore. This is a strict comparison at the stated opening
and credits. Other seeds can be cheap, and the input itself is
triangle-free, below first-failure order.

## 5. Remaining issue

The exact obstacles for this construction are an infeasible base,
impossible singletons and supported pins. Equation (2) demands
the latter two be expensive together for every feasible pairing
and projection. We do not know how to choose a pairing and
projection violating it at Ramsey order. In particular short
odd cycles can have dispersed exterior parts. The packing alone
does not pay for their deletion.

[Checks](pair_elimination.py) compare the closure with direct
choices, enumerate the outputs of small systems and test both
path constructions. These are finite regression checks.
