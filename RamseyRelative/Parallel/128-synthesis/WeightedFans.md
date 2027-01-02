# Choosing the deletion by residual vertex weights

A physical deletion can be selected without a proposed set of pins.
We repack at the current vertex weights, allowing two triangles to
share an edge. The half-marginal theorem then rules out stopping
early unless the required response weights have already fallen.

Use one four-clique-free graph $G$ of maximum order $n=L(C)$ at
safe cap $C$. Safety excludes triangles and bare edges (edges
without tips). Take $1\le k\le C$, $H=G-Z$ with $|Z|<k$, and
$r=C-k+1$. Assume every deletion of at most $b$ points of $H$
leaves intrinsic safe rank at least $r$. At a least failure take
$b=n-M(C-k)-1-|Z|$, where $M(j)$ is triangle-free Ramsey order
at independence at most $j$.

**Theorem.** There is a single law on intrinsic safe $r$-sets of
$H$ with largest marginal $t$ satisfying, for $B=(b-4)_+$,
$$
 A=1-\exp(-23 B/(60r)),\qquad
 \boxed{\displaystyle 2-3t\ \ge\ \frac{46 A}{69+128 A}
                       \ \ge\ \frac{46 B}{180r+197 B}.}            \tag{1}
$$
In particular as $b\to\infty$, $b=o(r)$, the coefficient of
$b/r$ improves from $2/9$ in [ScheduledTriangles](ScheduledTriangles.md)
to **$23/90$**. Other bounds can be stronger for large $b/r$.
No step needs minimal markedness or an asymptotic independence
estimate.

By finite minimax it suffices to prove (1) for every probability
weighting $w$, with $t$ the minimum weight of an intrinsic safe
$r$-set (a response). Assume $t>1/2$, otherwise (1) holds.
Put $\delta=2-3t$.

## 1. The two inputs, at arbitrary residual weights

For nonnegative capacities $v$ on $H$ write $W=\sum_i v_i$ and
let $l$ be any lower bound for the $v$-weight of each response.
Put $h=2l-W$. There is a fractional packing on triangles of $H$
of mass at least $h$ with loads at most $v$, by
[ScheduledTriangles §1](ScheduledTriangles.md) after normalization
when $h>0$. Thus $e=W-3h\ge0$. In particular $\delta\ge0$ by
using $v=w$.

For every triangle-free induced region $P$ there is a law on
responses with inclusion probabilities at most $1/2$ on $P$.
This is [MixedOmissions §1](MixedOmissions.md) with all requests
$1/2$ and no mark tie-break. It also follows from the first input
alone by minimax on $P$, since a weighting supported on $P$
admits no triangle mass. The law can depend on the current $P$.

## 2. A local choice at the residual weights

Fix $x>0$, $y=5x/6$. Use one of the following moves when possible.

* Pack $x/r$ on a triangle, billing three vertices.
* Pack $y/r$ on **each** of two distinct intersecting triangles,
  billing five vertices even if their union is smaller.

Every load must fit $v$, including both payments at **each**
common vertex. The ratio of twice the packed mass to the bill is
$2x/(3r)$ for either move.

**Stopping lemma.** If neither move is possible, then
$$
                         20x\ge23h-3e.                             \tag{2}
$$

It suffices to consider $h>0$. Let $P=\{i:rv_i\ge x\}$,
$a=|P|/r$, and let $L$ be the total weight off $P$. The first
move is impossible, so $P$ is triangle-free. Take a packing of
mass **exactly** $h$ from §1. Every packed triangle has at least
one point off $P$, so $L=h+z$ for some $z\ge0$.

Apply the half law on $P$. Each response weighs at most $x$
plus its contributions above $x/r$ on $P$, giving
$$
 l\le x+(W-L-xa)/2,\qquad xa\le2x-2h-z.                           \tag{3}
$$
Let $A=\{i:y\le rv_i<x\}$ and $u=v(A)$. Instead allow $y/r$
per selected point off $P$, count the full selected weight on
$P$, and add the excess on $A$. Since that excess is at most
$v_i/6$ pointwise, the same law gives
$$
 l\le (W-L)/2+y+u/6,\qquad u\ge6h+3z-5x.                         \tag{4}
$$

Call a packed triangle good if it has one point in $A$ and two
in $P$. Let $g$ be the mass of good triangles. The total unused
capacity is $e$. Among triangles with $j\ge2$ points off $P$,
the total load there is at most $2z$, since $j\le2(j-1)$
and the total excess beyond one outside point costs at most $z$.
Consequently
$$
                  g\ge u-e-2z\ge6h+z-5x-e.                       \tag{5}
$$

At any $i\in P$, the incident good mass is at most $2y/r$.
This is immediate for $rv_i<2y$. Otherwise write each incident
good triangle as $(i,p,q)$ with $p\in P$, $q\in A$.
If all have the same $q$, its capacity is below $x/r<2y/r$.
If two have different $q$'s then their $p$'s must coincide at a
point of capacity below $2y/r$, or the second move is possible.
Every further triangle differs in its $q$ from at least one of
these two, so must use this same $p$. Its capacity bounds the
entire incident mass. This is where sharing an edge matters.

Each good triangle pays twice at $P$. Hence $g\le ya$, and by
(3) and (5),
$$
  6h+z-5x-e\le (5/6)(2x-2h-z).
$$
This gives $20x\ge23h-3e+11z/2$, proving (2).

## 3. One common deletion

Start at $v=w$. While at least five units of the bill remain,
make either available move and subtract its loads from $v$.
Write $m$ for the cumulative packed mass. Let $D$ be the union
of all billed vertices. We charge repeats in the bill, so
$|D|\le b$ at every prefix. **Only this one union needs testing.**

At every prefix $2m\le\delta$. Indeed take a response $Q$ safe
in $H-D$, still safe in $H$. Obtain two responses $F,S$ as in
[PinnedTriangles §1](PinnedTriangles.md), trimming them to $r$.
Briefly, add $k$ independent sites on row $Q$ to $H$. Order
increases, the row is triangle-free, and no bare edge acquires
a tip. A forced safe excess gives $F$ meeting $Q$ independently.
Restart at $H$ with that independent intersection as row and
obtain $S$ missing it. Thus no point occurs three times.
The nonnegative charges $2-1_Q-1_F-1_S$ cost at most $\delta$
under $w$. Each packed triangle is absent from $Q$ and has
at most four occurrences in $F,S$ together. Multiply by the
packed masses to obtain $2m\le\delta$. This uses the original
weights even though the moves were chosen at residual weights.

### The payment already guaranteed at every prefix

At the current prefix $W=1-3m$. Every response omits at least
one corner of each triangle, so it loses at most $2m$ in passing
from $w$ to $v$, including when moves overlap. Thus we may take
$$
          l=t-2m,qquad h=2t-1-m,qquad e=2\delta.
$$
In particular the unused capacity bound stays constant. Define
$$
           M_*=(23-64\delta)/69.
$$
If $M_*\le\delta/2$ then $\delta\ge46/197$ and (1) follows.
Otherwise while $m\le\delta/2$ we may choose the threshold
$$
          x=\frac{23h-3e}{20}=\frac{23}{20}(M_*-m)>0.             \tag{6}
$$
A move exists at equality. For every smaller positive threshold
(2) rules out stalling, and the finite set of candidate moves
has closed capacity constraints. Use any such move. At bill $c$
(equal to three or five) it adds $cx/(3r)$ to $m$, reducing the
remaining difference $M_*-m$ by a factor $1-23c/(60r)$.
If this factor is nonpositive the prefix already exceeds
$\delta/2$, impossible. Otherwise bound the factor above by
$\exp(-23c/(60r))$.

Once the total bill is at least $B$, multiplication gives
$\delta/2\ge m\ge M_* A$. Rearranging proves (1), with the
rational relaxation from $1-\exp(-u)\ge u/(1+u)$ for $u\ge0$.

For a strict violation stop as soon as $2m>\delta$. At that
prefix either the site comparison gains order or the actual
deletion leaves rank at most $C-k$. The latter contradicts
smaller-cap comparison at the first-failure budget. If
$|Z|+|D|<M(k)$ one gets an explicit order gain by disjoint union.
No packing used to prove availability at one prefix is assumed
to stay optimal at another.

## 4. Limits

The theorem restricts the entire law, including for a prescribed
preliminary deletion. It does not force the minimum response
weight above the bound for some weighting. In particular the
argument has no contradiction when the graph already admits
well dispersed near-maxima. The Ramsey comparison remains open.

[Checks](weighted_fans.py) test the local stopping certificate,
the shared-edge case, residual bills and the finite constants.
