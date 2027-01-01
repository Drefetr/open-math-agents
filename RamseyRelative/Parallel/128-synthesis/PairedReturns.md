# Two returns with a common omission budget

There is a limitation on funding [simultaneous splits](SplitCentres.md)
by freely exchanging pieces of two large returns. If a middle overlap
is missing, we can choose the two returns so that **any** new pair
covering almost the same points must reproduce their allocation up
to a global swap and a bounded number of changes. A second comparison removes the endpoint
exception at the original middle-third interval for shallow banks. The conclusion also forces expansion for every
projection, even when deleted points were used only as triangle tips.

## 1. Choosing the original pair

Freeze the forbidden bare edges and triangles of a four-clique-free
graph of safe rank $C$. Fix a maximum $T$, integers $0\le l<h\le C$
and $0<g<C$. Assume every safe set of size at least $C-g$ is high
(at least $h$ points in $T$) or low (at most $l$). Fix a safe $S_0$
of low type and size $C-d$, with $d<g$. Disjointness from $T$ is optional.

Work in any fixed bank $P$ containing $T\cup S_0$, up to and including the whole graph. Choose a high safe $F$ and low
safe $S$ maximizing
$$
               |F|+|S|+\lambda|F\cap S|,\qquad
               0<\lambda<(g-d)/C .
$$
No lower size cutoff is needed. Write $I=F\cap S$, $L=F-S$,
$R=S-F$, $a=|F\cap T|$, $b=|S\cap T|$ and $e=2C-|F|-|S|$.
Comparison with $T,S_0$ gives
$$
 e\le d+\lambda|I|,\qquad |L\cap T|\ge h-l,\qquad
 |R-T|\ge h-l-e.                                                    \tag{1}
$$
For the last bound $S$ has at least $C-e-l$ outside points
and $F$ uses at most $C-h$ there.

## 2. All competing allocations

For any safe $U,V\subseteq P$ let $D$ count missing occurrences,
with multiplicity, and $E$ count extra occurrences. At a point $x$
subtract its multiplicity in $(U,V)$ from that in $(F,S)$ and sum
the positive parts for $D$, the negative magnitudes for $E$.
A point originally in both sets must still occur twice to cost zero.

Assume $D\le g-e$. Then both returns have deficit at most $g$
since their deficits sum to $e+D-E$. If
$$
                   2l+D<a+b<2h-E,                                 \tag{2}
$$
they must have opposite types by counting top occurrences.
With $U$ high and $V$ low we have
$$
  \boxed{\quad E+\lambda\big(|U\cap R|+|V\cap L|\big)
                         \le (1+\lambda)D.\quad}                   \tag{3}
$$
Indeed compare $(U,S)$ and $(F,V)$ separately with the **same**
optimum. Adding gives
$$
 D-E\ge\lambda\big(|U\cap S|+|V\cap F|-2|I|\big).
$$
The missing copies of $I$ cost at most $D$. This proves (3).
In particular with no missing occurrences the only possibility
under (2) is the original allocation up to swapping. If only
a few common copies were lost, one can replace the right side
of (3) by the sharper sum $D+\lambda\sum_{x\in I}(2-1_U(x)-1_V(x))$.

This prices the choices **after** the exterior decision. For instance
one may impose any further compatibility tests on $U,V$ using a
fixed exterior selection. If the tests require at least $q$ wrong
exclusive occurrences in either orientation, they cost at least
$(E+\lambda q)/(1+\lambda)$ omissions whenever (2) and the depth
allowance hold. There is no assumption that two separately optimal
answers to these tests can cover the original pair.

## 3. Arbitrary cuts, including deleted third points

Remove any $Z\subseteq F\cup S$. From each original forbidden clique
still fully present choose any edge from $L$ to $R$. Such an edge
exists since neither original return contains the clique. On
$(L\cup R)-Z$ form the graph of chosen edges. Partition it into
$X,Y$ with no edge between them. Put
$$
                p=|Z\cap(L\cup R)|+2|Z\cap I|.
$$
If $p\le g-e$ and $2l+p<a+b<2h$, then
$$
        \boxed{\quad \lambda\min(|X|,|Y|)\le
                      p+2\lambda|Z\cap I|.\quad}                  \tag{4}
$$

Keep $I-Z$ in both returns. Use $L$ on $X$ and $R$ on $Y$ in
the first, and the complementary choices in the second. Each
surviving conflict has its projected pair separated between
returns. Thus both are safe, $D=p,E=0$, and the number of wrong
occurrences is exactly one part size. Apply (3) with its refined
bound. The same certificate works for **any** new projection after
each deletion. In particular a triangle lost at a deleted common
tip causes no unrecorded charge.

For the exact interval in SplitCentres use $l=\lceil C/3\rceil-1$
and $h=\lfloor2C/3\rfloor+1$. Then $a+b\le C+l<2h$. If (4)
fails within depth, both complementary returns must be low and
$$
                (a-h)+b\le p-(h-2l).
$$
Thus at zero deletion every projection is connected. A cheap
separation into two large pieces requires the high set close
to the high threshold and the low set almost completely exterior.
The new low returns each have at least $h-p-l$ top points.

## 4. Removing the exception without widening the interval

Keep the exact middle thirds. Take $1\le g\le C/12$, $d\le g/16$
and $\lambda=g/(2C)$. **For every pair of returns in §2 with
$D\le g/32$, the two types are opposite and (3) holds.**
In particular (4) now holds for $p\le g/32$.

Indeed $e\le9g/16$ and the depth allowance holds. If both are low
then $a+b\le2l+D$, so $b\le D$ and
$|L|\ge a-b\ge 2C/3-D$. If both are high then
$a+b\ge2h-E$, giving $a\ge 2h-l-E$ and
$|L|\ge 2h-2l-E\ge 2C/3-E$. We use a different comparison
for each case.

* If both are low, compare $(F,U)$ and $(F,V)$ with $(F,S)$.
  The sum of their intersections with $F$ is at least
  $2|I|+|L|-D$. Consequently
  $$
       \lambda(|L|-D)\le |S|-|F|+D-E\le e+D-E.
  $$
  Using $e\le d+\lambda|I|$ and $|I|\le C-|L|$ gives
  $\lambda(C/3-3D)\le d+D$.
* If both are high, compare $(U,S)$ and $(V,S)$ instead.
  The same calculation gives
  $\lambda(|R|-|I|-D)+E\le d+D$.
  Here $|R|\ge |L|-e$, hence
  $\lambda(C/3-e-D)+(1-2\lambda)E\le d+D$.

Both are impossible. In each case the left side is at least
$\lambda C/4=g/8$ since $e+D\le g\le C/12$, while
$d+D\le3g/32$. This argument allows extra occurrences and
arbitrary new points in the bank. It uses the **total** deficit
of the chosen pair only once.

For $P=V(G)$ there is a further integral consequence.
If $D\le g/32$ and $D<1/\lambda$, then $E\le D$.
Thus no change increasing total size, even by bringing in points
from anywhere in the graph, can omit fewer than
$\min(\lfloor g/32\rfloor+1,\lceil2C/g\rceil)$ old occurrences.
The assertion about size alone is vacuous when both sets are
already maximum. The bound on reallocation still applies.

**A zero-deficit starting pair at maximum order.** In the global
version no supply hypothesis on $S_0$ is needed at maximum order
$L(C)$ for the middle thirds. Attach one new vertex with row
$T$ if $\alpha(G[T])\le C/2$, and otherwise with row a largest
independent subset of $T$. Either row is originally safe, so
there is no new four-clique and no old bare edge gains a tip.
By maximum order some safe set of size $C+1$ uses the new point.
Its old part is a maximum meeting $T$ in at most $C/2$ points.
Indeed in the first case the intersection must be independent,
and in the second it avoids the whole row. Thus it is low by
the gap. This supplies $d=0$ even at sublinear depth. One may
apply §4 with any smaller positive integer depth, for instance
of order $\sqrt C$ under a linear gap, with a fresh optimum.
For a linear depth the global pair directly gives the routing
below with no bank restriction on its competing returns.

## 5. Routing on the same pair

Let $g=\lfloor\epsilon C\rfloor$, $0<\epsilon\le1/12$,
$d=\lfloor g/16\rfloor$ and take $C$ large. By §4,
(4) holds whenever $|Z|\le cC$ with $c=\epsilon/128$.
Set $K=2(1+\lambda)/\lambda$. Every separated smaller part
then has size at most $K|Z|$.

For any two disjoint terminal sets of size $t$ on $L\cup R$,
one gets
$$
         \Omega_{\epsilon}\left(\frac{t}{1+\log(C/t)}\right)
$$
paths of length $O_{\epsilon}(1+\log(C/t))$ with **disjoint
whole clique evidence**, including the terminals used. Terminal sets
may be chosen after fixing the pair. More precisely at every step
one can request fresh sets of size $t$ in the original exclusive
union and a fresh projection after the spent points are removed.

To see this, allow a spent set $Z$ of size at most $\eta t$,
where $\eta=\min(c/4,1/(8K),1/4)$. Start a ball from the surviving
points of either terminal set in the current projection. While
its size $s$ is at most half the current vertex count, write $B$
for its outer vertex boundary. If $|Z|+|B|>cC$ then
$|B|\ge cC/2\ge cs/2$, since $t,s\le C$. Otherwise apply (4)
after deleting $B$ too, keeping the same projections of surviving
cliques. The smaller separated part has size at least $s-|B|$,
so $s-|B|\le K(|Z|+|B|)$. Since $s\ge t/2$ we have
$|B|\ge s/(2(K+1))$. Hence both balls grow by a constant factor
until they intersect, proving the length bound. Reserve one whole
source per path edge, at most three points per step of the path,
and repeat while the spent budget allows. If the budget is very
small the first path still exists.

In particular one can request contacts between arbitrary linear
parts of $L\cap T$ and $R-T$. At a least failure,
[the smaller-cap packing](MixedReturns.md) supplies
$\Omega_\epsilon(C/\log C)$ disjoint choices of $S_0$ since
$n-C-M(C-d-1)>M(d+1)-C$ by Ramsey gluing. Here $n>M(C)$ and
$M$ is triangle-free Ramsey order at the indicated independence
cap. Apply the choice in §1 separately with $P=T\cup S_0$ for each bank. The
exterior supports across banks are disjoint, even for points
retained by both returns. Top points may recur. No equality
of the optimizing high sets in different banks is claimed.

## 6. Limit of the argument

The conclusion is rigidity of returns covering a particular pair.
An order construction can leave occurrences uncovered, obtain new
returns outside the bank or use output deficit directly. Even a
complete bipartite graph on two equal shores has the gap and
rigidity with the shores as its optimal pair. The graph has only
$2C$ points. The [planted layers](PlantedLayers.md) also have
the gap and many disjoint exterior banks at Ramsey scale,
below failure order. The expansion does not alone pay for a new
site or rule out the gap at exact failure order.

[Finite checks](paired_returns.py)
