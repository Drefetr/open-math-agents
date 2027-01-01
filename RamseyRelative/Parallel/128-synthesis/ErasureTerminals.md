# Exact switches and a simultaneous test of all their alternatives

Use the [maximum-order choice](DistanceRecovery.md) at the least
failing cap. First maximize order $n=L(C)>M(C)$, then minimize
marked edges, then bare edges. A safe set avoids bare edges and
triangles of the original four-clique-free graph $G$. It has size
at most $C$. Here $M(C)$ is maximum triangle-free order at
independence at most $C$. We use [Ramsey growth](RankLoss.md).

**Result.** There are $\Omega(C/\log C)$ mutually anticomplete
forbidden cliques with exact private exchanges on **every edge**.
Choose one anchor per clique, arbitrarily. There is a single split
test on these cliques. Failure forces one exterior selection of
deficit $O(\sqrt C)$ on which $\Omega(\sqrt C)$ different cliques
are blocked at **every** vertex simultaneously. For each such
clique we can exhibit the complete set of chosen blockers, one
per vertex, together with a physical conflict between anchor rows
hit by its anchor blocker. These packages are vertex-disjoint
across the chosen cliques. The number obtained also grows at least
as the deficit times $\Omega(\sqrt C/\log C)$.

The selection can avoid a prescribed common deletion. Enlarging
the split lets us exclude even the union of many entire erasure
witnesses. The exact exchanges themselves use different maxima.
We do not claim a common maximum realizing all switches.

## 1. Obtaining private switches

Fix, before doing any packing, a safe $(C+1)$-set $W_e$ in $G-e$
for every edge $e=uv$, by the two tie-breaks as in
[CompanionForest](CompanionForest.md). Every original forbidden
clique there contains $e$, and there is at least one. Hence
$W_e-u$ and $W_e-v$ are exact maxima differing only on $e$.

Take any packing of $q$ vertex-disjoint original forbidden cliques.
Keep at least
$$
                 q/(1+3C+6(C+1))                              \tag{1}
$$
of them so that they are mutually anticomplete and every $W_e$
for an internal edge misses every other kept clique. Indeed each
clique sees at most $3C$ others by edges since neighbourhoods are
safe. Its at most three witnesses together hit at most $3(C+1)$
others. Symmetrize these latter arcs. The average degree bound
$3C+6(C+1)$ holds in every subfamily, so minimum-degree greed
proves (1). A maximal packing has $3q\ge n-C$, since the remainder
is safe. This gives the asserted supply. The argument also works
on any prescribed disjoint packing with its actual $q$.

Call the kept cliques $K_i$. For an edge $uv$ of $K_i$, the
common part $W_{uv}-\{u,v\}$ blocks **every** vertex of every
other $K_j$. Indeed otherwise one could add that vertex to
$W_{uv}-u$, since it has no contact with $v$. All these blockers
lie outside the whole bank, by anticompleteness. In fact for any
choice of one vertex per other clique, project each of its blockers
to any one exterior point in it. Every subfamily reaches at least
its size in distinct projected points. Otherwise delete those points
from the same maximum and insert the subfamily. This argument
does not require the third vertex of a marked triangle to belong
to the witness of its edge.

## 2. The split and a finite return test

Open the union $U$ of $m$ such cliques. Put $W=V(G)-U$.
For $v\in K_i$ a blocker means a singleton bare neighbour in
$W$ or a pair in $W$ forming a triangle with $v$. For any safe
$S\subseteq W$ write $d=C-|S|$. At most $d$ indices have **any**
vertex with no blocker in $S$. Take one such vertex per index.
They return together by anticompleteness. This remains true after
arbitrary further removals from $S$, with the updated deficit.

Fix an anchor $a_i\in K_i$ and start its row with the union of
all its exterior blockers. Spend every obstruction as in
[ActivationDepth §3](ActivationDepth.md), with no thinning and no
restriction on charging pairs twice. Explicitly, spend shared
points first. Then spend any entire original forbidden clique in
the row union or any edge there touching a live singleton.
After each step keep only blockers wholly unspent and recompute
rows. Record the spent points and their current owners.
Records are disjoint and have size at most three. Each involves
at least two rows, since a neighbourhood is safe and a bare
neighbour is isolated there. A disabled blocker has a first spent
point which listed its anchor as owner.

Choose any $Y\subseteq W$. Replace $U\cup Y$ with more than
$|U|+|Y|$ sites of a triangle-free graph. Each site requests
some indices, with adjacent sites requesting disjoint sets.
Join it to the remaining points of its requested final rows.
The row union is safe, adjacent sites have disjoint neighbourhoods
in the exterior, and no old bare edge gains a tip. Thus the
output is four-clique-free, site edges are bare, and any selected
site excludes every surviving complete blocker of its requested
anchors by bareness or a triangle.

For each independent set of $j>0$ sites consider every originally
safe $S\subseteq W-Y$ missing all live blockers at the $l$
distinct requested indices (missing means containing none in
full). If at least $j$ indices anywhere in the bank have an
available alternative, $S$ admits $j$ simultaneous returns. It
suffices to pass this test for $d<j$, or to rule out such $S$
altogether. Then the output has cap at most $C$ and gains order.
One can also use the stronger test of taking several vertices
per clique when jointly compatible.

At maximum order there must be an actual excess with $d<j$.
It has the following additional property. There are at least
$$
                     \left\lceil(l-d)/13\right\rceil             \tag{2}
$$
disjoint packages when $l>d$. A package consists of a requested
$K_i$, a blocker in $S$ at **each** vertex of $K_i$, and the
first record hit by its anchor blocker. All anchor blockers
in $S$ are disabled. The other blockers need not be disabled.

To prove (2), with $r$ packages taken drop from $S$ all previously
chosen blockers and every selected point of every record meeting
one of those blockers. Each blocker has at most two points.
Each point costs at most two deletions including itself since
records are disjoint and a three-point record is a triangle.
Thus the new deficit is at most $d+12r$. While $l-r>d+12r$,
some unused index is blocked at every vertex on this remainder.
Take one blocker per vertex there and its anchor's first record.
This record cannot intersect an earlier blocker, since its selected
points would have been dropped. This proves full disjointness.
Inside a package the blockers can overlap, but their union has
at least two points. A point adjacent to an entire bare edge
would support it, and one adjacent to an entire triangle would
give a four-clique.

## 3. Scale and common exclusions

Take $m=\Theta(C/\log C)$ from (1). For $|Y|\le m$ use
[ActivationDepth §1](ActivationDepth.md) with empty incompatibility
graph on all $m$ indices. Its proof keeps more than $5m$ sites
before request pruning, which is unnecessary here. In particular
they pay for the whole opening of size at most $4m$. With
$s=\lceil A\sqrt{m\log m}\rceil$, every independent $j$-set
requests $l\ge\lambda\max\{s,jm/s\}$. Hence $d<j\le s$ and
$d=o(l)$ uniformly. Equation (2) gives the stated bounds, all
on **one** selection per test. An obstruction involving only a
single blocked endpoint per index cannot explain failure.

Here is a wider range. For integer
$$
 A\sqrt{m\log m}\le s\le m/(1024\log m),\qquad N=M(s),
$$
take $A$ sufficiently large that $N\ge 16m$. For **every**
$|Y|\le N/4$ one can force (2) with
$$
                   d<j\le s,\qquad l\ge jm/(8s).                \tag{3}
$$
Indeed in a triangle-free extremizer of order $N$ peel closed
neighbourhoods of nonempty independent sets of size $j$ with
fewer than $jN/(4s)$ open neighbours in the remainder. The chosen
sets together are independent, so the total loss is at most
$s+N/4$. The remaining sites pay for $3m+N/4$. Label each index
independently uniformly in the original extremizer. A site requests
the indices labelled by its original neighbours. Requests on
adjacent sites are disjoint. The union for a fixed independent
$j$-set has binomial mean at least $jm/(4s)$. The probability of
falling below half that bound is at most $\exp(-jm/(32s))$,
summable against $N^j$ since $N\le s(s+1)$. Fix successful labels.
This proves (3) using the same records for every veto.

At the upper end $N=\Theta(C^2/\log^5 C)$. For example take
$Y$ to include the exterior parts of all witnesses of any
$\lfloor N/(12(C+1))\rfloor$ designated bank cliques. The
selection and all chosen blockers now avoid those witnesses.
The unselected points of a record need not avoid them.

## 4. The same indices on many exact maxima

Here is a joint version in which the exact switches constrain
the **same packages**. Prescribe $h\ge1$ bank edges with witnesses
$W_1,\ldots,W_h$ (subscripts now name witnesses). Take
$$
 s=\lceil A'\sqrt{hC\log C}\rceil,\qquad
 1\le h\le c(C/\log C)^{1/5}
$$
for large absolute $A'$ and small absolute $c$. In addition to the
common selection $S$, use the common part of each switch, meaning
$W_a$ minus both endpoints of its edge. On
$$
                \Omega\left(\frac{1}{h^2}
                          \sqrt{\frac{C}{h\log C}}\right)            \tag{4}
$$
common indices, take one complete package of §2 in $S$ and
one blocker per vertex of the same clique in **each** switch's
common part. All exterior evidence is disjoint between columns
of this array. The entire $S$ row, including its records, misses
the exact rows. Different exact rows may reuse evidence within
one column. Both exact maxima of each switch support its
whole row simultaneously.

**Proof.** In (3) exclude the exterior of the prescribed witnesses
and every record touching that exterior. This costs at most
$3h(C+1)\le N/4$. We can require also $l=\Omega(ms/N)$.
Indeed the low-degree estimate of [ActivationDepth §1](ActivationDepth.md)
leaves fewer than $N/4$ vertices of degree below $\eta s$ for
small absolute $\eta$, since $N=\Theta(s^2/\log s)$. Discard those
sites after peeling, retaining original labels and neighbourhoods.
More than $3m+N/4$ sites remain for large $C$. For any independent
$j$-set the same binomial mean is also at least $\eta ms/N$.
Use the half-mean bound on that very same variable as in (3).
Thus (2) supplies $b=\Omega(\sqrt{C/(h\log C)})$ packages.
Discard the at most $h$ indices carrying the prescribed edges.
The remaining packages miss all prescribed witnesses, even on
unselected record points.

After $r$ columns let $Z$ be the exterior points already used
in the exact rows, so $|Z|\le6hr$. In each exact row at most
$|Z|$ remaining indices have even one vertex without a blocker
avoiding $Z$, by the insertion argument of §1. Thus at most
$6h^2r$ remaining indices fail in at least one exact row.
As long as $b-h-r>6h^2r$ choose an index succeeding everywhere
and take its blockers in all rows. This proves (4). In particular
one prescribed switch gives $\Omega(\sqrt{C/\log C})$ simultaneous
columns. We have not assumed that disjoint blockers in different
maxima can be chosen for a fixed vertex. The same singleton
could be compulsory in every one of them.

## 5. What remains

The exact maxima in §1 already block all the other alternatives.
They might do so entirely by live contacts. The split forces
a common selection using disabled contacts, even away from
prescribed exact maxima. The remaining obstruction is that
these cross-row records can coexist with complete blockage of
all alternatives. We have no bound making the veto of all such
packages fit the site surplus. This is a conditional order gain
and a necessary structure at maximum order, with no new threshold
or Lean claim. See [finite checks](erasure_terminals.py).
