# Many complete groups blocked in one selection

A Ramsey anchor can represent a group of pivots even when no
one pivot works throughout. This gives two prices in one
maximum-order graph. At the full Ramsey price a failure forces
a completely blocked group. At any fixed linear deletion price
it forces **linearly many** such groups in one near-maximum,
even with simultaneous matching on every bounded subcollection.
The groups surviving this test are fixed before projecting
their triangle blockers.

## 1. A fixed graph and an adaptive comparison

Use a four-clique-free graph $G$ of safe cap $C$. Safety excludes
triangles and bare edges. Open an independent set $A$ of $t$
pivots partitioned into $b$ nonempty groups $A_i$. Delete also
$Y$ outside $A$, leaving $W$. Take disjoint rows $D_i\subseteq W$
with safe union in $G$. Install a triangle-free graph $Q$ of
sites on the induced exterior. A site $v$ sees exactly the rows
it requests, indexed by $J_v\subseteq[b]$, with disjoint
requests at adjacent sites. As in [SubstituteRows](SubstituteRows.md)
site edges are bare, no four-clique appears and no original bare
edge gains a tip. One can instead check safety of each combined
row separately.

For an independent nonempty site set $I$ let $J$ be its request
union. For each possible exterior part $T$ of a safe selection
with $I$, form the active records
$$
 \{a\}\cup F,\quad a\in A,\quad F\subseteq T,
$$
where $F$ is an original bare neighbour singleton or the opposite
pair of a triangle at $a$. In particular $T$ uses the actual
output supports, possibly including unselected sites. Write
$\tau_T(B)$ for the minimum cover of these records restricted
to $a\in B\subseteq A$, allowing both pivots and points of $T$.
Define
$$
 g_T(B)=|B|-\tau_T(B),\qquad A_J=\bigcup_{i\in J}A_i .
$$
This is the maximum net gain by dropping points of $T$ and
returning members of $B$ in $G$. Indeed dropped points and
omitted pivots must cover the records, and any cover works by
independence. Thus $0\le g_T(B)\le C-|T|$. On disjoint pivot
sets these gains are superadditive by taking the union of covers.
Equivalently $\tau_T(B)$ is the minimum matching number over
all projections of each $F$ to one of its points, by the cover
argument of [SharedBlockers](SharedBlockers.md).

**Recovery test.** If $g_T(A_J)\ge |I|$ throughout, the order
gain at unchanged cap bound is $|Q|-t-|Y|$. It suffices that
at least $|I|$ requested groups individually have positive
gain. They can even use overlapping payments in $T$.

Conversely if $|G|=L(C)$ and $|Q|>t+|Y|$, there is one
selection with
$$
 d=C-|T|<|I|,\qquad
 \tau_T(A)\ge t-d,\qquad g_T(A_J)\le d.                         \tag{1}
$$
Indeed an output excess must use sites. Its old part is
originally safe. In particular **at least $|J|-d$ requested
groups** have zero gain, meaning that every projection admits
a matching saturating that group.

For an integer $L\ge1$ discard from $J$ disjoint subcollections
of at most $L$ groups with positive gain on their union until
none remain. At most $d$ subcollections were discarded. On the
remaining at least $|J|-Ld$ groups every union of at most $L$
groups has a saturating matching for every projection. The
matchings may differ. The same $T$ and group list work for all
of them. A direct record containing a singleton isolated in
its requested combined row, or a pair inside that row, never
occurs on the requested side. A substitution paying all
requested indices as in SubstituteRows also cannot fire when
$|J|\ge|I|$.

## 2. Two prices

Use the nonanchors of a triangle-free extremizer of order $M(b)$
and independence $b$, requesting adjacent anchors. Then
$|J|\ge |I|$ by appending the unrequested anchors. Thus
$$
                   |Y|< M(b)-b-t                              \tag{2}
$$
forces (1) with $d<b$ and at least one completely blocked
requested group. This works with arbitrary group sizes.

**Linear price theorem.** Fix $K\ge1$ and an integer $L\ge1$.
There is $\eta>0$ such that for all sufficiently large $b$,
whenever $t+|Y|\le Kb$, (1) holds with at least $\eta b$
requested groups surviving the discard rule and
$d\le b/(4L)$. In fact the deficit can be made an arbitrarily
small fixed fraction of $b$ by increasing $L$.

Choose a fixed triangle-free graph $F$ of order $m$ and
independence $a$ with $m/a>8KL$, possible by
[Ramsey growth](RankLoss.md). Use $\lfloor Kb/m\rfloor+1$
disjoint copies as $Q$. For large $b$ it has more than $Kb$
sites, at most $2Kb$ sites, and independence at most $b/(4L)$.
Independently for each group and copy assign that group to
one uniform site of the copy. This respects every site edge.
We claim there is an assignment with
$$
                  |J|\ge L|I|+b/(4m)                           \tag{3}
$$
for all nonempty independent $I$.

Every site receives at least $b/(2m)$ groups with probability
tending to one, by the binomial lower tail and a union bound.
This handles $|I|\le b/(4mL)$. For larger $I$, a fixed group
misses it with probability
$\prod_D(1-|I\cap D|/m)\le\exp(-|I|/m)$ over copies $D$.
Missing at least half the groups has probability at most
$2^b\exp(-b|I|/(2m))$. Even summing over $2^{2Kb}$ choices
tends to zero. Hence large independent sets hit more than
half the groups, sufficient by the independence bound.
This proves (3) and the theorem with $\eta=1/(4m)$.

In particular no separate witnesses for individual groups
can be combined to satisfy this obstruction. One can use a
single assignment for every deletion of the stated size by
restricting preassigned rows, with the excess allowed to change.

### Growing subcollections at almost the Ramsey price

There is also a trade with much smaller deficit. Put
$N=t+|Y|+1$ and choose any integer $a$ with $M(a)\ge N$.
Suppose
$$
 q=\lfloor b/(4a)\rfloor\ge 16\log(2N).
$$
Then in (1) we can insist on $d<a$ and at least
$q(d+1)/16$ requested groups surviving with
$L=\lfloor q/16\rfloor$. In particular the survivors have
matching capacity on all subcollections through this growing
scale, at once.

Take any $N$ vertices of that Ramsey graph, so both maximum
degree and independence are at most $a$. Adapt the draws in
[SparseRequests](SparseRequests.md). At each site take $q$
distinct uniform groups in succession, excluding those already
used there or at earlier neighbours. At least $b/2$ choices
remain since $(a+1)q\le b/2$. We can achieve
$$
                         |J|\ge q|I|/8                         \tag{4}
$$
for every $1\le |I|\le a$. Indeed for $j$ sites put $r=qj$
and $s=\lfloor r/8\rfloor$. Failure confines the draws to
some $s$ groups. Conditional on the history at any relevant
draw, this costs a factor at most $2s/b$. Summing over sites
and groups gives at most
$$
 N^j (eb/s)^s(2s/b)^r
 \le N^j [2e^{1/8}(s/b)^{7/8}]^r
 \le N^j 2^{-r}
$$
since $s/b\le1/32$. The sum over $j$ is below one. Now
$|J|-Ld\ge q(d+1)/16$ follows from (4).

For $N=O(b)$, [Ramsey growth](RankLoss.md) allows
$a=O(\sqrt{b\log b})$. Thus one selection within that deficit
works on subcollections of size $\Omega(\sqrt{b/\log b})$.
The same proof reaches $N$ up to a sufficiently small constant
times $b^2/\log^3 b$, taking $a$ of order $b/\log b$. These
asymptotic readings alone need the growth estimate. The
linear price theorem keeps more groups when $d$ is small.

### A test on pairs using only original cliques

For paired pivots, take the direct tests on their common row
out of each blocker list. Also omit every paid blocker.
Look for two disjoint remaining blockers with safe union.
If both come from one list, include a blocker from the
other list too and require the whole union safe.

Indeed a completely blocked group requires nonempty active
lists on both sides and no point common to all active
blockers, since such a point would pay for two returns.
For sets of size at most two, empty intersection has a
subfamily of size at most three witnessing it. In the
pairwise intersecting case this must be the three edges
of a triangle, impossible within the safe selection.
Thus it suffices to keep only the disjoint-pair cases,
using at most three blockers in total. In the singleton
case these are simply two distinct compatible points on
opposite lists. The linear price forces these local
certificates for linearly many pairs **with safe union
across all those pairs**. If no single pair passes,
(2) already gives a recovery.

## 3. A separation at arbitrary width

Use $b$ pairs of pivots $a_i,b_i$. Each pivot sees two private
points, both adjacent also to a private vertex $z$ for that
pivot. Use disjoint sets $X,Y'$ of size $m>M(2b)$, completely
joined to one another. All $a_i$ see all of $X$ and all $b_i$
see all of $Y'$. From each point $x$ of these sets run a
private path $x f_x g_x$. There are no other edges. The graph
is triangle-free.

Each private four-cycle contributes at most two. Each path
contributes at most one plus its root indicator, with at most
$m$ roots selected. Taking the private points and all roots
on one side attains $C=4b+3m$ with no pivots. Thus simply
opening the pivots saves zero rank.

Let $D_i$ consist of the four private points at pair $i$.
For every requested pair at least one pivot can return,
since its private points are absent and the exterior cannot
meet both sides. Either pivot can fail. Equation (2) gives
gain $M(b)-3b$ at zero further cost, positive for all
sufficiently large $b$. This gain is superlinear in $b$.

Two comparisons on this opening clarify the role of grouping.

* With full original pivot neighbourhoods and disjoint requests
  across site edges, sites requesting an $a$ form an independent
  set by shared $X$, and likewise for $b_i$. With the usual
  expansion $|J|\ge|I|$ on individual pivots, each family has
  at most $2b$ sites. This gives at most $4b$ in total.
* Even arbitrary disjoint individual rows under the prepayment
  rule of SubstituteRows, with tests fixed before payment,
  leave all roots uncertified for $b\ge2$. For a selected root
  $x$, the only exterior points appendable to **every** safe
  exterior set containing it are $x,g_x$. Indeed $f_x$ and
  opposite roots conflict with $x$. Every other point except
  $g_x$ and $x$ has a neighbour compatible with $x$ (use the
  private path or the private two-edge star). Thus $2b$
  disjoint nonempty substitution tests are impossible.
  Direct tests can assign the singleton $x$ to only one
  pivot, whereas $b$ pivots use it. Paying all roots already
  exceeds the individual Ramsey credit.

These controls separate sufficient mechanisms below extremal
order. The open step is to rule out the common families in
(1) at some choice of opening in a first failure. In particular
the theorem does not assert that the direct rows capturing
private blockers necessarily have safe union.

[Checks](grouped_returns.py) exercise the opening, exact
cover gains, the forced substitute calculation and the
simultaneous discard rule.
