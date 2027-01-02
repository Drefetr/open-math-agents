# A common deletion price across all hubs

The shortage in [RemotePentagons](RemotePentagons.md) pays a cap
drop directly. One need not delete any of the external supports
of the distant region. More generally, at the least failing cap
a single exceptional set of order $O(r^2\log(2+r))$ suffices
simultaneously for **every** hub and every choice of candidates
at price $r$ per rank. Outside it, a shortage of $k$ forces
more than $rk$ points in the distant region, with a version
requiring actual surviving triangle witnesses.

In particular all five-point obstructions of that paper, even
at different hubs and without any separation assumption, have
a common bounded set meeting their **candidate pairs**. This
rules out unbounded repetitions on disjoint pairs in an actual
first failure. It does not rule out one exceptional pair or
a shortage distributed over a much larger region.

## 1. Turning a shortage into a deletion

Let $G$ be four-clique-free with safe rank at most $C$. A safe
set avoids triangles and bare edges (edges without a tip).
Write $s_G(V')$ for rank on $V'$ with witnesses frozen in $G$,
and $s(G[V'])$ for intrinsic rank with witnesses recomputed.
The latter is at most the former.

Fix $h$, let $B$ be its distance-two layer and $D$ the vertices
at distance at least three, including infinite distances.
For $A\subseteq D$ safe in $G$, let $r_B(A)$ be the largest
matching from $A$ along edges of $G$ into a **single** originally
safe subset of $B$. Write
$$
             k=|A|-r_B(A),\qquad F=A\cup(N_G(A)\cap D).
$$
Then
$$
                    s_G(V(G)-F)\le C-k.                         \tag{1}
$$
Indeed for each originally safe $T$ outside $F$, all edges
between $A,T$ go into $B$. By König take a vertex cover of
these edges of size at most $r_B(A)$. Removing it from
$A\cup T$ leaves a safe set of size at least $|T|+k$. The
cover may change with $T$. An equivalent proof is to project
each crossing forbidden clique to one crossing edge and cover
only those edges. The latter allows any smaller upper bound
valid for every $T$ after choosing the projections.

At the least failure write $n=|G|=M(C)+e$, $e>0$, where
$M(a)$ is the largest triangle-free order at independence
number at most $a$, and $M(0)=0$. Smaller-cap comparison
applies to the intrinsic remainder. Thus for $k>0$
$$
           |F|\ge n-M(C-k)=\Delta_k(C)+e\ge M(k)+e.              \tag{2}
$$
For example $s$ anticomplete five-point obstructions at one
hub, with independent combined candidates, cost at most $5s$
and drop at least $s$ ranks. Indeed a matching into one safe
set uses at most one edge per candidate pair. This deletion
does not use the sizes of the other layers. The next argument
removes the common hub and separation requirements for finding
a bounded exceptional set.

## 2. One set for all prices up to r

Fix a positive integer $r$. Choose $W\subseteq V(G)$ maximizing
$$
                        |W|-r\,s(G[W])                           \tag{3}
$$
and of smallest order among ties. Put $H=G[W]$, $c=s(H)$,
$d=C-c$, $E=V(G)-W$. Comparison with the whole graph and
minimality give
$$
 |E|\le rd,\qquad
 c-s(H-Y)< |Y|/r\quad(\varnothing\ne Y\subseteq W).              \tag{4}
$$
For $d>0$ the same comparison as (2) gives
$\Delta_d(C)+e\le |E|$. In particular
$$
 |E|\le r\max\big(\{0\}\cup
       \{j:1\le j\le C,\ \Delta_j(C)+e\le rj\}\big)
       =O(r^2\log(2+r)).                                        \tag{5}
$$
Indeed $M(j)=\Omega(j^2/\log(2+j))$ by
[Ramsey growth](RankLoss.md), so $M(j)<rj$ implies
$j=O(r\log(2+r))$ by monotonicity of $x/\log(2+x)$.
When $d=0$ there is no exceptional point. For
$r=o(C/\log C)$ we have $d=o(C)$ and $|E|=o(n)$.
All smaller prices work in this same $W$.

There is also a constructive dichotomy without optimizing (3).
Start with the full graph. Whenever some deletion loses $j>0$
intrinsic ranks at cost at most $rj$, perform it and recompute.
The total cost telescopes to at most $rd$. If it is less than
$\Delta_d(C)+e$ at positive depth, the current graph is a
smaller-cap counterexample. Otherwise (5) applies throughout.
An exhaustive stopping rule gives (4). One may instead stop
when a specified class of cheap deletions runs out, obtaining
only the exclusions for that class. For instance, repeatedly
take any pair of Section 1 with both candidates still present,
positive shortage and original $|F|\le r$, deleting $F\cap W$.
To see the rank drop, repeat the cover proof **in the current
induced graph** with independent candidates. A safe exterior
selection there remains safe in $G$, and the same original
edge matching bounds the cover. This works even if the hub was
deleted earlier or the new pair is adjacent to earlier pairs.

### Nested exceptional sets for all prices

One can choose the sets in (4)–(5) nested as $r$ increases,
without asserting that separate optimizers of (3) are nested.
At each step take a deletion minimizing the ratio of order
lost to positive rank lost, continuing to the empty graph.
These ratios are nondecreasing. A cheaper next ratio would
make the union of the two successive deletions cheaper than
the first, by the weighted average identity for their actual
rank drops. For any $r$ take the prefix with ratios at most
$r$. Its total cost is at most $rd$, and the stopping condition
is exactly the strict inequality in (4) for nonempty deletions.
This single order therefore gives the conclusions below at
every integer price. Empty remainders give vacuous statements.
This is an existence proof, with no efficiency claim for finding
the minimum ratio.

## 3. A matching inside one surviving near-maximum

Fix $W$ from (3). For any nonempty $Y\subseteq W$ and any
$A\subseteq Y$ safe in $H$, take one intrinsic maximum $T$
of $H-Y$. For every forbidden clique of **$H$** in $A\cup T$
choose any one of its crossing edges. In every such projection
the chosen edges contain a matching of size at least
$$
               |A|-\lceil |Y|/r\rceil+1.                         \tag{6}
$$
In fact a smaller cover would leave more than $c$ safe points
of $H$ by (4). The same $T$ works for every $A$ and every
projection. For $|Y|\le r$ it is a maximum of $H$ and the
matching saturates $A$. This includes sets $A$ with internal
edges. For an independent $A$, project each active blocker at
each label onto either selected endpoint at will. A pair
blocker contained in $T$ must have a tip **in $H-Y$**, since
otherwise that pair is intrinsically bare there.

The support convention matters. A bare edge of $H$ may have
been marked in $G$. If only original blockers are desired,
use $s_G(W)$ in (3) and $s_G(W-Y)$ throughout (4) and (6).
The proof of (5) still works by intrinsic comparison. This
second version supplies original blockers but does not require
new tips in the remainder. The optimizing sets need not agree.

## 4. Remote witnesses after adaptive vetoes

Use the intrinsic version. Take **any** original hub, even in
$E$, and independent $A\subseteq D\cap W$ of positive shortage
$k$ measured in $G$. Put $a=|A|$. For any extra veto
$Z\subseteq W-A$ with $a+|Z|\le rk$, apply (6) with
$Y=A\cup Z$. Project a blocker meeting $B$ to a point in $B$
whenever possible. At most $a-k$ matches land in $B$, since
$T$ is safe in $G$. Thus at least
$$
                  k+1-\lceil (a+|Z|)/r\rceil                      \tag{7}
$$
distinct candidates have distinct representatives of wholly
distant blockers in this same $T$. A bare blocker costs one
point. For a triangle blocker both opposite points are distant
and a tip survives outside $Y$, possibly in a different layer.

Taking $Z=(F\cap W)-A$ if it fits gives a contradiction, so
$$
                           |F\cap W|>rk.                         \tag{8}
$$
Alternatively (8) follows immediately by applying (1) within
$H$ and then (4), using the original layers. If $rk\ge a$,
repeatedly veto a chosen blocker and, for a pair, one surviving
tip. Each round uses at most three points. This gives at least
$1+\lfloor(rk-a)/3\rfloor$ disjoint exterior records with
their support, possibly at repeated candidates. Different rounds
need not use the same maximum. If all candidates are unmarked
already in $G$, the records are singletons and there are at
least $rk-a+1$.

In particular take $r=5$. Every deficient pair with $|F|=5$
has an endpoint in the **same** bounded $E$. A family of $s$
disjoint such pairs therefore has $s\le |E|$, even if all
their other contacts overlap. More generally one may take
$r$ growing, excluding every footprint with cost per missing
representative at most $r$ away from the exceptional set.
These conclusions use no lower bound on individual Ramsey
jumps. They leave open how to handle the exceptional set or
force sufficiently many cheap shortages in the first place.

[Checks](rank_resilience.py) exercise both rank conventions,
projection choices and cumulative deletions on finite controls.
No numerical Ramsey endpoint is used.
