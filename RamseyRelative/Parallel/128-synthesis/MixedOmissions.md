# Omission requests above one half

[ScheduledTriangles](ScheduledTriangles.md) gave triangle mass
$2t-1$, which vanishes at half. Here arbitrary omission requests
up to **one** are possible subject to local constraints. Edges and triangles get different dual prices, with a discount
for marks whose tips all lie outside the region. Smaller-cap comparison then puts the
largest marginal strictly below half on **every triangle-free
region**, with a separate law allowed for each region. At the
half boundary on any region, one can force a positive packing
of actual triangles.

## 1. The request polytope

Use one four-clique-free graph $G$ of maximum order $n=L(C)$
at safe cap $C\ge1$, with fewest marked edges at this order.
A mark is an edge on a triangle. Safety excludes triangles and
bare edges (those with no tip). Fix
$$
  1\le k\le C,\quad |Z|<k,\quad H=G-Z,\quad
  s=k-|Z|,\quad r=C-k+1,\quad \epsilon=s/(2C).
$$
All responses are intrinsic safe $r$-sets of $H$. Fix **any**
region $U\subseteq V(H)$. Prescribe $0\le q_v\le1$ there, with
the following constraints only inside $U$.

| Object | Maximum sum of requests |
|---|---:|
| Edge bare in $H$ | $1$ |
| Edge marked in $H$ with no tip in $U$ | $1+\epsilon$ |
| Triangle | $1$ |

**Theorem.** There is a single law on responses omitting each
$v\in U$ with probability at least $q_v$. With no mark tie-break
the same statement holds with $\epsilon=0$. Tips outside $U$
matter for the distinction between the first two rows.

### Serving a safe set of lagging points

Let $A\subseteq U$ be safe in $H$, hence $|A|\le C$. Give it
arbitrary nonnegative priorities $a_v$. We can find two responses
whose total priority of omissions, counted with multiplicity, is
at least $2\sum_{v\in A}a_v q_v$.

Write $\alpha^*$ for the maximum of $a\cdot y$ subject to
$0\le y\le1$ and $y_v+y_w\le1$ on edges of $H[A]$.
Every such edge is marked in $H$. The vector
$(q_v-\epsilon)_+/(1-\epsilon)$ is feasible, so
$$
              a\cdot q\le\alpha^*+\epsilon(a(A)-\alpha^*).       \tag{1}
$$
There is an independent $I\subseteq A$ with
$\alpha^*=a(I)+a(W)/2$, where $N=N_{H[A]}(I)$ and
$W=A-(I\cup N)$. Indeed for an optimal $y$ draw a uniform
threshold in $(1/2,1)$ and take $I$ above the threshold.
Giving $I,N,W$ values $1,0,1/2$ is feasible and dominates $y$
in expectation coordinatewise. For $y_v\le1/2$ the probability
of being in $N$ is at most $1-2y_v$ by the largest neighbour
value. For $y_v>1/2$ the point is never in $N$. Fix an optimal
outcome. Every independent subset of $W$ has priority at most
$a(W)/2$ since it could be combined with $I$.

Attach $k$ independent new vertices to $H$, each with row
$I\cup W$. This row is safe. No four-clique forms, and no edge
bare in $H$ gains a tip. The order exceeds $n$. A safe excess
uses at least one new point and supplies a response $F$ missing
$I$ and meeting $W$ independently. Indeed the contacts to $I$
are bare and a row edge cannot accompany a new vertex.

Start again at $H$. The independent row $J=I\cup(F\cap W)$
can be avoided by a second response $S$ while also missing
**any** $s$ or fewer points of $A-J$. To prove this, add the
specified points incident to no mark of $G$ to the row.
They are isolated in $H[A]$ since an incident edge there would
be marked. Physically delete the other specified points, each
incident to a mark of $G$. Attach $k$ independent sites on the
enlarged independent row. Order increases, or is unchanged with
a strict mark decrease. In the latter case exactly $s>0$ points
were deleted in addition to $Z$ and all new contacts are bare.
The old part of a forced excess avoids the whole row, and is
safe also in $H$ upon restoring deletions. Take $r$ old points.

The baseline omissions have priority at least $2a(I)+a(W)$.
Use the extra exclusions on the heaviest up to $s$ points of
$A-J$. Each gives one additional omission in $S$. They pay
at least
$$
 \frac{s}{C}\big(a(N)+a(W-F)\big)
 \ \ge\ 2\epsilon\big(a(N)+a(W)/2\big)
 =2\epsilon(a(A)-\alpha^*).
$$
This proves the claim by (1). Without the tie-break simply
use row $J$ without extra exclusions.

### A common sequence

After $j$ rounds let $l_v$ be $2jq_v$ minus the number of
omissions so far. The set $A=\{v:l_v>0\}$ is safe: an entire
forbidden clique there would have fewer than $2j$ omissions,
though every response missed at least one member. Use the claim
with priorities $(l_v)_+$. If $u_v$ is the new omission count
in this pair, $\sum (l_v)_+(2q_v-u_v)\le0$. Since increments
are bounded by two, the potential $\sum (l_v)_+^2$ increases
by at most $4|U|$ per round, by
$(x+y)_+^2\le x_+^2+2x_+y+y^2$. Thus the empirical law after
$j>0$ rounds misses every target by at most $\sqrt{|U|/j}$.
A subsequential limit proves the theorem. The original
[one-half schedule](OmissionSchedule.md) has a better prefix
error in its narrower range.

## 2. One packing, three prices

Let $w$ be probability weights supported on $U$ and suppose
every response weighs at least $t$, with **no restriction** on
$t$. There is one fractional packing with loads at most $w_v$.
Write $B$ for mass on edges bare in $H$, $A$ for mass on marked
edges without a tip in $U$, $E$ for mass on edges tipped inside
$U$, and $D$ for mass on triangles. Then
$$
             B+(1-\epsilon)A+E+2D\ \ge\ t,\qquad
             2B+2A+2E+3D\le1.                                     \tag{2}
$$
Indeed minimize $w\cdot x$ for $x=1-q$. On the three types the
lower bounds on sums of $x$ are $1,1-\epsilon,2$. The law
proves the minimum is at least $t$. One subtlety is that the
dual needs no extra variables for $x\le1$. For this purpose
include **all** edges marked in $H$ with bound $1-\epsilon$,
and in addition give edges inside a triangle in $U$ bound $1$.
These extra bounds hold for $x\le1$ by the triangle constraint.
Now truncating a nonnegative feasible $x$ at one preserves
feasibility, since the opposite edge of a triangle has sum at
least one. Linear programming duality supplies the packing,
including the internal triangle edges at profit one. Such an edge mass
must be distinguished from a bare
edge in the deletion argument below.

## 3. The triangle-free case

If $H[U]$ is triangle-free there are no extra edge variables,
so $D=E=0$. Take an optimal packing
with at most $N=|U|$ positive columns, using a basic optimum.
Suppose deleting any at most $b$ points of $H$ leaves intrinsic
safe rank at least $r$. Put $\rho=\min(1,\lfloor b/2\rfloor/N)$
for $N>0$. Delete both endpoints of the heaviest
$\lfloor b/2\rfloor$ packed bare edges, or all if fewer.
They carry at least $\rho B$. A surviving response in $H$
omits both endpoints there and at least one on every other
bare edge. Its omitted weight is at least $(1+\rho)B$ by
the load bounds. Thus
$$
       t\le 1-(1+\rho)B,\qquad
       t\le(1-\epsilon)/2+\epsilon B .
$$
Eliminating $B$ gives
$$
           t\le\frac12-\frac{\epsilon\rho}
                               {2(1+\rho+\epsilon)}.              \tag{3}
$$
By finite minimax the same bound holds for the smallest largest
marginal on $U$ of a law on responses. No single law across
different regions is asserted. In particular, for any given safe
$r$-set, some response meets it in strictly fewer than $r/2$
points when $b\ge2$, by averaging the intersection.

At the least failure $n>M(C)$, with $M(j)$ the triangle-free
Ramsey order at independence number at most $j$, use
$b=n-M(C-k)-1-|Z|$. This is at least $M(k)-|Z|\ge k+1$ by
disjoint union and $M(k)\ge2k$. Thus (3) is strict even at
$k=1$. A violation forces a successful site operation or a
physical deletion leaving rank at most $C-k$, contradicting
smaller-cap comparison. If total cost including $Z$ is below
$M(k)$, disjoint union with the cap-$k$ triangle-free extremizer
directly increases order.

## 4. The boundary with triangles

Use any weights $w$ supported on $U$ with minimum response
weight $t$, and put $g=\epsilon\rho/(1+\rho+\epsilon)$ with
$N=|U|$. For any triangle cover $Y$ in $U$, apply (3) on
$U-Y$ (where the margin can only improve). This gives
$t\le w(Y)+(1-w(Y))(1-g)/2$. A minimum fractional triangle
cover rounds to a cover by taking all coordinates at least
$1/3$. Hence the maximum fractional triangle mass satisfies
$$
              \nu_w(U)\ge\frac{2t-1+g}{3(1+g)}.                  \tag{4}
$$
This works even just **below** half. For $t>1/2$ one can also
take the bound $2t-1$ from
[ScheduledTriangles](ScheduledTriangles.md).

For a stronger statement at $t\ge1/2$, take a minimax weight
vector attaining this optimal minimum on the given region with
smallest positive support $U_0$. Assume $b\ge2$. No edge bare
in $H$ lies in $U_0$. Otherwise subtract the smaller endpoint
weight at both ends. Every response loses at most that amount,
so renormalization gives minimum at least $t$, contradicting
minimal support or optimality. The mass cannot vanish, since
a response can avoid both endpoints by the deletion hypothesis.
On every triangle-free subset of $U_0$ use $B=0$ in (2).
Thus (4) holds on this support with **$g=\epsilon$**, without
the factor from the deletion budget.

### Two deletion lists on the same cover

In fact every triangle cover $Y$ on $U_0$ satisfies a tail bound.
Take any $Y_1,Y_2\subseteq Y$ of sizes at most $s-1,s$
respectively. They may overlap. Then
$$
       w(Y)\ge 2t-1+w(Y_1)+w(Y_2).                              \tag{5}
$$
First assume every point of $Y_2$ is incident to a mark in $G$.

Use $Q=U_0-Y$, safe in $H$ since the support has no bare edges.
Delete $Y_1$ from $H$ and attach $k$ independent sites on $Q$.
The order increases. A row edge that lost all tips can regain
support, but no edge bare in $H$ can. A response $F$ safe in
$H$ misses $Y_1$ and meets $Q$ independently. Restart at $H$,
delete $Y_2$ and attach $k$ sites on $Q\cap F$. This row is
independent. If order ties, $|Y_2|=s>0$ and marks decrease.
The resulting response $S$ misses $Y_2$ and $Q\cap F$.
Counting weights in $F,S$ gives (5), including both charges
on $Y_1\cap Y_2$. If $Y_2$ includes points incident to no
mark of $G$, move them from its deletion to the independent
row. They are isolated on $U_0$ since no edge there is bare in
$H$. This proves the same statement for unrestricted covers.

In particular a cover needs at least $2s$ points if $t>1/2$
and at least $2s-1$ if $t=1/2$. Indeed a cover of size at most
$2s-1$ fits in the union of the two lists, and for size at most
$2s-2$ a nonempty cover can have a positive overlap. The empty
cover is already excluded by (4). Consequently a maximal
disjoint triangle family in $U_0$ has at least
$\lceil(2s-1)/3\rceil$ members. In an optimal law the common
marginal on $U_0$ also gives $|U_0|\le r/t$.

In particular **any region with triangle transversal number
below $2s-1$** admits one response law strictly below half on
that whole region at first-failure order. Otherwise its minimal
optimal support contradicts (5). Also, for every response $R$,
use $Y=U_0-R$ in (5) and take the heaviest points for both
lists. Since $w(Y)\le 1-t$,
$$
        2t-1\le w(Y)\left(1-\frac{2s-1}{|Y|}\right)
        \le (1-t)\left(1-\frac{2s-1}{|Y|}\right).
$$
In particular $2-3t>0$ and every response misses at least
$(2s-1)(1-t)/(2-3t)$ distinct support points.

These are restrictions on simultaneous recoveries in the
original extremal graph. They do not force the low-marginal
laws on different regions to agree or prove that their existence
gives an order gain in all cases.

[Checks](mixed_omissions.py) test the local service, the
schedule, the distinction between edge types and the dual prices.
