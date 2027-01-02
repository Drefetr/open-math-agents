# Clearing shared contacts with one simultaneous return

Use the graph, hub and profile class $A$ of
[HubPlacement](HubPlacement.md). Delete the hub and any further
vertices, $q$ deletions in total, leaving $H$. All safety, bare
edges and tips below are intrinsic to $H$. A safe set contains
neither a triangle nor an edge without a tip. Write
$$
 d_i=C-\max\{|T|:T\text{ safe in }H,\ i\in T\}.
$$

**Result.** For distinct independent requests of deficit at least
$a$, one may strip the same $a$ contacts from all their neighbourhoods
before placing a triangle-free template of independence at most $a$.
The trimmed rows individually may have avoidance deficit only one.
There is also a trade between repetitions and trimming, and the
physical contacts can be different for different requests.

## 1. A selection-dependent payment

Use a triangle-free template $J$ of independence at most $a$.
Assign each position $v$ a request $i_v$ of deficit at least $a$,
possibly repeatedly. Take a row $R_v\subseteq N_H(i_v)$ and put
$D_v=N_H(i_v)-R_v$. Adjacent positions must have disjoint rows.
For every nonempty independent $U$ in $J$ put
$$
 B_U=\{i_v:v\in U\},\qquad D_U=\bigcup_{v\in U}D_v.
$$
Assume $B_U$ is safe. Include in $D_U$ also all common neighbours
in $H$ of adjacent members of $B_U$. This last payment vanishes
for independent requests. Let $s_H(D)$ denote maximum size of a
subset of $D$ safe with tips frozen in $H$.

**Theorem.** If for every such $U$
$$
 \boxed{\quad s_H(D_U)+|U|-|B_U|\le \max_{i\in B_U}d_i,\quad}        \tag{1}
$$
attaching the template with these rows keeps cap at most $C$.
Consequently $|J|\le q$ by maximum order, and $|J|<q$ if the rows
satisfy the joint profile hypotheses of HubPlacement. Independent
rows always qualify for the latter conclusion.

**Proof.** Each row is triangle-free and each internal edge has
its original tip $i_v$ in $H$. No template edge acquires a tip and
no four-clique occurs. Every safe exterior part $T$ is safe in $H$.
With selected positions $U$, it misses the isolates of each selected
row and takes no edge of that row.

Suppose $|T|+|U|>C$. Then $C-|T|<|U|\le a$, so **none** of the
requests occurs in $T$. Now
$$
                         (T-D_U)\cup B_U
$$
is safe in $H$. Indeed each bare neighbour was omitted or is a row
isolate. Every link edge at a request either meets the omissions or
was tested by that request's selected site. Two adjacent requests
have all their common tips removed and the requests themselves are
safe. The displayed selection contains every request, so
$$
       |T|+|B_U|-s_H(D_U)\le C-\max_{i\in B_U}d_i.
$$
This contradicts excess by (1). The empty template selection is
harmless. At equality of orders the profile conclusion follows
directly from HubPlacement (1).

Only the simultaneous payment needs to be bounded. For instance
when all rows are pairwise disjoint and the requests form a safe set,
the extra common tips for pairs already lie in the union of omissions.
They cannot be retained at both ends.

## 2. A concentration test after arbitrary trimming

Write $M(a)$ for the triangle-free Ramsey order at independence $a$.
Take a pool $P$ of independent requests with $d_i\ge a$ and choose
**any** $D$ with $s_H(D)\le t\le a$. Retain $R_i=N_H(i)-D$.
On $P$ let $F_D$ join intersecting retained rows. Put $m=q+1$,
or $m=q$ if these retained rows are jointly eligible in HubPlacement.
For example the latter holds for independent rows or when all
requests are outside $A$ and trimming removes only whole lower
link components and isolates.

Suppose $m\le M(a)$ and let $J$ be any $m$-point triangle-free
template with $\alpha(J)\le a$. For any positive integer $b$ with
$$
                         \lceil a/b\rceil\ge t
$$
one has
$$
 \boxed{\quad
 \alpha(F_D)<\chi_b(J),\qquad
 |P|\le \operatorname{degen}(J)(1+\Delta(F_D))
                    +\lfloor(m-1)/b\rfloor .\quad}                \tag{2}
$$
Here $\chi_b$ is the minimum number of colours in a proper colouring
with classes of size at most $b$. Degeneracy means the smallest
possible maximum number of earlier neighbours in a vertex order.
Take the empty pool separately.

Indeed assign each colour a distinct request with pairwise disjoint
retained rows. On any $j$ selected positions at least $\lceil j/b\rceil$
distinct requests return. Since $j-\lceil j/b\rceil$ is nondecreasing,
(1) holds. This proves the first bound. For the second, assign
positions greedily in a degeneracy order. Each earlier neighbour
forbids at most $1+\Delta(F_D)$ indices including its own, and
at most $\lfloor(m-1)/b\rfloor$ indices are full. A completed
assignment gives the same contradiction.

At $t=1$ all colour repetitions are free. In fact **for every
single point removed** and any weights on the pool, some retained
row has closed intersection mass at least $1/\operatorname{degen}(J)$
when this denominator is positive. Otherwise the greedy assignment
avoids the forbidden mass at each step with $b=m$. At $t=a$ take
$b=1$. In particular every $m$ requests must retain a common
neighbour of some pair outside **every** allowed $D$. In the
strict-order version there is no restriction on which components
$D$ cuts. Equivalently the set of points seeing at least two of
any $q+1$ requests has frozen safe rank greater than $a$ whenever
$q+1\le M(a)$. Use that entire set as $D$ if its rank is too small.

## 3. A near-maximum containing the actual shared blockers

There is a stronger conclusion than the rank bound in Section 2.
Assign $q+1$ distinct independent requests of deficit at least $a$
bijectively to any triangle-free $J$ of independence at most $a$.
For each physical point $x$ take **any maximal independent subset**
of the positions whose requests see $x$, in the graph induced
by $J$ on those positions. Retain $x$ precisely there. Do this
simultaneously, once for each point. A lost contact at $v$ is
therefore retained at a template neighbour of $v$.

Then there is an intrinsically safe $T$ in $H$ of size $C-d$,
$0\le d<a$, and an independent set $U$ of exactly $d+1$ positions
whose rows pass on $T$. For every selected position project every
actual blocker in $T$ at its request (bare singleton or whole link
edge) to **any** of its points omitted at that position. This is
possible by passing. Let $P_v$ be the resulting set of points.
For every projection and every nonempty $B\subseteq U$,
$$
         \left|\bigcup_{v\in B}P_v\right|
             \ge |B|+\max_{v\in B}d_{i_v}-d.                    \tag{3}
$$

Indeed the installation gains one vertex, so a safe excess exists.
Restrict its positions to $d+1$, leaving its exterior unchanged.
No request is in $T$. Dropping the indicated union permits the
simultaneous insertion of the requests in $B$, proving (3).
This also holds at $q$ positions whenever the chosen retention
satisfies the profile rule.

In particular **at least $a+1$ distinct points in this one
near-maximum** each see requests on both sides of the template
cut $U,V(J)-U$, with the retained end outside $U$. Even after
forbidding any $a-d$ of the projected points, Hall gives distinct
remaining blockers for all selected positions. The same $T,U$
work for all projections after the retention is fixed. This gives
a way to seek a contradiction by choosing contact ownership before
the excess is known.

## 4. Why individual trimmed deficits lose the gain

Fix $a\ge2$, take any triangle-free template on $r$ positions with
independence $a$, and use $r$ independent requests. In a bipartite
remainder give each request one private leaf and all the same $a$
additional neighbours. The common points and leaves give cap
$C=r+a$. Taking any nonempty group of requests sacrifices the
common points and the corresponding leaves, so each deficit is
exactly $a$. All original rows intersect. Strip the $a$ common
points. Each private row now has avoidance deficit exactly one.
Nevertheless one site per request works by (1), and the old
exterior maximum survives. This even permits $r=M(a)$.

The common allowance is sharp for this prescribed construction.
Use $a+1$ common points and remove one private leaf. The cap is
still $r+a$. The best selections through any given request use
the leafless request too and have size $r$, so every deficit is
still $a$. Stripping the entire common set leaves one empty row.
That site alone with the exterior maximum exceeds cap. This does
not exclude other assignments or partial trimming.

These are local controls. In the actual hub graph the price now
forces shared contacts to persist after a common loss, with a
simultaneous safe witness among them in the strict-order version.
It remains open to force a large enough high-deficit pool or turn
that surviving set of common contacts into recovery.

[Checks](shared_trimming.py).
