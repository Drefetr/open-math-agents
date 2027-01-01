# Simultaneous exterior routes and a common smaller-cap witness

The path conclusion of [ExteriorExchange](ExteriorExchange.md) is
for one safe fresh selection at a time. Here the fresh region can
be arbitrary. Each of its points is used at most once **across
all layers**, with a prescribed old matching in each. A shortfall
produces one induced graph to compare at smaller cap. Minimizing
over all triangle projections has an exact formula involving an
ordinary independent set. There is a separate packing result with
no shared triangle vertices at all.

## 1. Simultaneous matching with a common cut

Work in one four-clique-free graph $G$ of safe rank $C$. Safety
excludes its bare edges and triangles. For each $i=1,\ldots,k$
use a safe set $S_i$ with an old return policy as in
[ExteriorExchange §1](ExteriorExchange.md). Thus there are $p_i$
old rows, with right slots $S_i$, and a matching rank $r_i$ on
the slots. Use separate copies of the slots in different layers.
Write
$$
 g_i=p_i-r_i(S_i),\qquad \delta_i=C-|S_i|-g_i,\qquad
 R_i(X)=|X|+r_i(S_i-X)-r_i(S_i).
$$
Omitting $X$ still permits an original safe response of size
$C-\delta_i-R_i(X)$ within the remaining slots and old options.
The empty policy is allowed.

Take a common fresh region $V$ disjoint from all layers and
records, anticomplete to all chosen options. No internal safety
is required of $V$. In each layer project every original forbidden
clique meeting both sides inside $V\cup S_i$ onto one crossing
pair. Denote the resulting slot neighbourhood of $A\subseteq V$
by $N_i(A)$. Fix arbitrary maximum old matchings.

A route augments from one fresh point via a projected pair and
then alternates within that layer to a free slot. Require
vertex-disjoint routes in the graph with separate layer copies
and **one** copy of $V$. Their maximum number is
$$
 L=\min_{A\subseteq V}
       \left(|V-A|+\sum_i R_i(N_i(A))\right).                    \tag{1}
$$
Indeed join the old graphs to the common fresh rows. The gain
in matching size over the old total equals the maximum route
count by symmetric difference. No increasing path can start
at an old row, since fresh rows were unmatched and hence cannot
be internal on a path. To compute the joint deficiency, prescribe
the fresh part $A$ of a left subset. Its slots are already paid
for. In each layer the remaining maximum deficiency on old rows
is $p_i-r_i(S_i-N_i(A))$. Subtract also the slots already paid
for and add $|A|$. Maximizing and subtracting from the joint
left order gives (1) after removing the old matching sizes.
The matching deficiency identity is proved in the preceding
note. The minimizing $A$ can be read from alternating reachability
from all unmatched rows of a joint maximum.

Put $v=|V|$ and $M(j)$ equal to the triangle-free Ramsey order
at independence at most $j$, with $M(0)=0$. Define
$$
 B=\min_{0\le c\le C}\left(
    b_c+\sum_i(c-\delta_i)_+\right),\qquad
 b_c=(v-M(c))_+\ (c<C),\qquad b_C=0 .                           \tag{2}
$$
All caps are integers. **If $L<B$, a minimizing $A$ gives
$|A|>M(c)$ and intrinsic rank at most $c<C$**, where
$$
                   c=\min_i(\delta_i+R_i(N_i(A))).
$$
Indeed any originally safe subset of $A$ accompanies the response
in each layer separately. No projected crossing pair remains
and the options have no fresh neighbours. Intrinsic safety in
$G[A]$ implies original safety. The rank sum in (1) is at least
$\sum_i(c-\delta_i)_+$, proving the claim including exclusion
of $c=C$. Thus at a least failing cap we must have $L\ge B$.
This argument does not combine safe responses from distinct layers.

## 2. Eliminating the projection choices

Let $L_*$ be the minimum of (1) over all projections. For arbitrary
$X_i\subseteq S_i$ retain in $V$ just the points individually
safe with **each** $S_i-X_i$. Join two retained points if together
they make a triangle with a point of some $S_i-X_i$. Denote this
ordinary graph by $J_X$. Then
$$
 L_*=\min_{(X_i)}\left(v-\alpha(J_X)+\sum_i R_i(X_i)\right).     \tag{3}
$$
In (1) take $X_i=N_i(A)$. No crossing clique can survive between
$A$ and any $S_i-X_i$, so $A$ is independent in $J_X$. Conversely
take a maximum independent set $A$ in $J_X$. Every crossing
conflict has a point in $V-A$ or in $X_i$. Project through that
point, giving $N_i(A)\subseteq X_i$. Monotonicity gives the
reverse inequality. Edges of $G[A]$ unrelated to the retained
slots are allowed. The set $A$ itself need not be safe.

In particular the search can use any independent set in $J_X$
to certify a shortfall. Formula (3) does not claim a polynomial
algorithm for minimizing over projections.

## 3. Paying for all the vertices of each forbidden clique

Suppose now the $S_i$ are physically disjoint. We can pack
vertex-disjoint original forbidden cliques, each meeting $V$
and a single $S_i$, with the following guarantee. After the
packing, **any** choice of one slot and one fresh point in each
packed clique permits simultaneous routes from those points
through those slots. Here choose the indicated edges as the
projections of the packed cliques. Only the cliques themselves
must be physically disjoint. Alternating tails may use other
slots of these cliques and old rows are local copies.

Write $m$ for the packing size, $a$ for the number of its
triangles with two slots, and $b$ for those with two fresh
points. At first failure the construction gives
$$
                 2m+a+b\ge L_*\ge B.                            \tag{4}
$$
More precisely, letting $U_i$ be the used slots and $A$ the
untouched fresh points, put $c=\min_i(\delta_i+R_i(U_i))$.
Then
$$
 v-|A|=m+b,\qquad m+a\ge\sum_i(c-\delta_i)_+,\qquad
                   |A|\le M(c)\quad(c<C).                       \tag{5}
$$
Failure of the last bound again yields an actual smaller-cap graph.

**Construction.** Start with empty $U_i$. In layer $i$ close
$U_i$ by including all slots whose addition leaves $R_i$
unchanged. The closure has rank $R_i(U_i)$ by submodularity
as proved in [ExteriorExchange §3](ExteriorExchange.md).
While possible take any original crossing forbidden clique
on untouched fresh points and slots outside this layer's
closure. Mark all its points used and recompute. For any
choice of representatives, each chosen slot increases rank
over all earlier chosen slots since it increased rank over
all earlier used slots. Thus the representatives have full
dual rank. By (1), restricted to the chosen fresh points and
their single indicated contacts, they all route.

At termination no crossing conflict remains on $A$ and the
slots outside the closures. Omit the closures and use the old
responses. This bounds intrinsic rank on $A$ by $c$ as before.
Counting the used vertices proves (5). In (3) take the closures
as $X_i$. Then $A$ is independent in $J_X$ and the total rank
is at most $m+a$, giving (4). Its first inequality works even
without first-failure order.

The two-slot loss is sharp **even against the worst projection**.
Take a triangle-free graph $F$ on one layer of slots, with one
distinct fresh tip per edge seeing just its two ends. Use no
old rows. The layer is safe, the only triangles are the indicated
ones and the graph is four-clique-free. Each projection routes
exactly the number of distinct chosen endpoints since tips are
private. Minimizing gives the vertex cover number
$L_*=|F|-\alpha(F)$, whereas the largest physical packing has
size $\nu(F)\le |F|/2$. Take $F$ of order $M(t)$ and independence
at most $t$. Then $L_*=(1-o(1))|F|$, and $\nu(F)$ is at least
$L_*/2$ by taking the endpoints of a maximal matching as a
cover. These controls are below first-failure order. Indeed the
tips are independent and a maximum matching leaves at most
$t$ slots unmatched, so even the tip count grows at least
linearly in the number of slots. The whole order is only
linear in the safe rank.

## 4. Scale with many different near-maxima

Use the first-failure opening of
[TwoRecordExterior §3](TwoRecordExterior.md), writing $w$ for
its record count $b$, $d=\lceil w/q\rceil$, $n=|G|$ and
record union $W$. There $w=\lfloor C/q^3\rfloor$, $q=C^{o(1)}$
dominates every fixed log power, $n=\Theta(C^2/\log C)$,
and $|W|+|Z|=o(M(d))$. Take
$$
              k=\lfloor M(d)/(4C)\rfloor=C^{1-o(1)}
$$
disjoint exterior selections of size $C-d+1$ as in §4 there.
Use any policies on the common records and let $V$ be the
complement of $N_G[W]$ and the layers. Thus
$n-v\le 3w(C+1)+kC$. The bound on this larger loss need not
fit the budget to extract the layers after excluding the record
neighbours.

Choose $D=\lceil K\sqrt{wC\log C}\rceil=o(C)$ for sufficiently
large absolute $K$. We have $k=o(w)$ by the Ramsey growth
estimates in that note. Disjoint union and the same estimates
give $n-M(C-D)\ge M(D)>3w(C+1)+3kC$. Therefore in (2) caps
at most $C-D$ cost more than $kC$, and larger caps give
$$
                   L_*\ge B\ge k(C-D-d+1).
$$
In (5) at most $2kC$ fresh points are used, so $c>C-D$.
Consequently the physical packing satisfies
$$
            m+a\ge k(C-D-d+1),\qquad m\ge k(C-D-d+1)/2 .
$$
Thus all but $o(kC)$ slots are used by **one** disjoint packing
of actual crossing conflicts, even with the representative
freedom in §3. If $a=o(kC)$, almost every slot gets its own
distinct clique. Otherwise there are $\Omega(kC)$ disjoint
supported internal edges with distinct fresh tips along a
subsequence where the proportion stays positive.

### Repetition with no fresh point reused

Keep any $j$ of the $k$ layers, $1\le j\le k$, and repeat them
$h=\lfloor w/j\rfloor$ times. Each repetition can prescribe new
policies on the same records. Use distinct slot copies but the
same $V$, with a point consumed forever when it occurs anywhere
in a packed clique. The proof of §3 works verbatim on the copies,
since every comparison with the untouched region uses just one
layer. Inside each repetition the cliques are physically disjoint.
Across repetitions only the original slots may recur.
The total fresh use is at most $2jhC\le2wC$. Increase $K$ above
so that $M(D)>3w(C+1)+kC+2wC$. Again $c>C-D$ in (5), and in
**each** layer copy at least $C-D-d+1$ slots are used, since
$R_i(U_i)\le |U_i|$.

Put $\epsilon=\sqrt{(D+d)/C}$. In each original layer all but
$\epsilon C$ points occur in at least $(1-\epsilon)h$ repetitions
by counting missed incidences. Each occurrence supplies either
a bare neighbour, a pair of adjacent fresh neighbours, or a
fresh tip on an edge to another slot. All these fresh sets are
disjoint across distinct packed cliques. In particular for one
prescribed layer $h=w=C^{1-o(1)}$. If a recurring slot uses
two-slot triangles in at least $h/3$ copies, then it either
has at least $\sqrt{h/3}$ different partners or one fixed spine
has at least $\sqrt{h/3}$ distinct fresh tips. This last count
alone does not ensure any particular spine recurs.

The conclusions are about matching and physical witnesses.
The fresh points routed in a layer need not form a safe set.
In particular a successful flow does not supply a return.
The outstanding step is to force a shortfall in (2) or (5)
for a permissible choice, or to turn the packed conflicts into
a common rank reduction. [Checks](simultaneous_routes.py)
compare all projections on deterministic small systems with
the common-cut formula and test the representative freedom.
