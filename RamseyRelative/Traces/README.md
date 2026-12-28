# Can both terminal sides pay for the whole walk?

**There are uniform sufficient recurrences and genuine families with
unbounded debt where they work. The unrestricted comparison remains
open.** We also give an obstruction to deciding the cost of repairs
from the original links, even with all independent-set trace heights
on those links and the full paid ledger.

Use the [parent notation and inventory](../README.md). A noncolourable
K₄-free host $G$ of safe cap $C$ loses $d=k+1$ vertices $D$ in a
paid walk. On $F=V\setminus D$ each of $H_0,H_1$ keeps all ambient
bare edges and one marked colour of a single good signing. Each is
triangle-free, and every independent set in it is ambient-safe.
Write $N=|F|$. The comparison sought has order $N+d$ and independence
at most $C$. It may use new labels or edges. No step assumes that
safety survives arbitrary changes to the old graph.

## Three ways to use both sides

**1. Copy restrictions and merge.** For $U,V\subseteq F$ let
$a=\alpha(H_0[U])$ and $b=\alpha(H_1[V])$. If $a+b\le C$ and

$$
 |U\cap V|-|F\setminus(U\cup V)|+\min(a,b)+2(C-a-b)\ge d,
$$

the whole order is recovered. [Live.md](Live.md) proves this using
the matching construction of Xu, Xie and Radziszowski. It gives an
integer recurrence $D(c)$ over the two trace profiles that permits
repeated restrictions, overlap, and switching signs between leaves.
For instance, $t$ leaves of equal budget $s$ can gain
$s\sum_{j<t}\operatorname{popcount}(j)$ vertices by balanced merging.
The notation $D(c)$ for a number in that file is separate from the
deleted set $D$.

**2. Mix the old edges before paying.** Keep red on one block and blue
on the other, and connect them by the ordered rule in
[Switch.md](Switch.md). The two block maxima must use common cuts.
For a resulting triangle-free $K$ of cap $C$ put
$a_K(B)=\alpha(K-B)$ and $p=\lceil d/4\rceil$. Use four disjoint
independent subsets $U_+,U_-,V_+,V_-$. The following six tests suffice
to add $4p$ vertices, after which we may restrict.

$$
 \begin{aligned}
 a_K(B)&\le C-p &&\text{for each of the four subsets},\\
 a_K(U_s\cup V_s)&\le C-p-1 &&\text{for both signs }s.
 \end{aligned}
$$

The formula is exact for that batch construction. On two triangular
prisms, the mixed choice has independence six after adding four
vertices, whereas either unmixed choice under the same connections
has seven. This example distinguishes the indicated operations only.

**3. Reserve part of the cap for a safe set.** [Screen.md](Screen.md)
uses a safe anchor $X$ of size $j$, including possibly all of $D$.
Discard the old vertices individually incompatible with $X$ and
complete each terminal side separately on allowable link edges.
Only residual conflicts need to be covered on the chosen side.
For example if $D$ is safe and $2d\le C$, it suffices for the
individual discards and a residual cover together to cost at most
$M_3(d)$. This argument also strengthens the paid-width inequality
using the larger of two independent-set ranks at **each** root.
The ranks are necessary constraints on the same walk. Independent
optimisation per root does not construct a common output graph.

## Exact edits, and what the tests do not see

[Joint.md](Joint.md) evaluates any simultaneous change on an exposed
boundary. It includes old traces that become possible when old edges
are erased. With prescribed new neighbourhoods $A_x$ one must erase
every old edge inside some $A_x$. If no other old additions are
allowed, these erasures alone are optimal. The resulting exact test
has a positive and a negative trace family for one deletion and a
capacity test over independent classes for a batch. A three-vertex
path shows why individually successful edits need not coexist.

[Blocker.md](Blocker.md) considers an arbitrary new neighbourhood
while keeping all old edges fixed. Simultaneous one-step failure at
$N\le 2C$ is impossible for a genuine one-deletion host. In general
each blocked side decomposes into balanced complete bipartite components
and a part with strict neighbourhood expansion on independent sets.
Each old triangle needs two vertices in the union of the two expanding
parts. If one side has balanced half-order $b$ and $p$ expanding
components, rebuilding and gluing pays at least $b+p-1$ vertices for
a nonempty side. The paired structural conclusions do not propagate
automatically through rewiring.

[Release.md](Release.md) and [Hitting.md](Hitting.md) use a selector
and guard construction, with attribution in the former. For any finite
family of nonempty subsets with positive integral costs, write $\tau$
for the minimum weight of a hitting set. One can prescribe such a
system separately at each of $d$ cores. Every paid walk deletes one
vertex per core. Keep the old guard edges and allow $b_x$ omissions
of incident bare edges at each erased vertex. The minimum attainable
independence number is exactly

$$
                   C+|\{x:b_x<\tau_x\}|.
$$

The lower bound permits changing all the other old edges. The upper
bound keeps either induced terminal side and uses identical new
neighbourhoods for both. With the old guard edges kept, restricting even one root to its
original neighbours forces an excess of at least one. Apply the lower
bound argument on just that root together with the old vertices.

In particular disjoint six-cycles versus disjoint triangles **in the
index system** give thresholds $3m$ versus $4m$ per root. The hosts
have the same order, cap, marked structure, live choices, payments,
both terminal degree lists, and trace feasibility at every size on
the union of the original links. Even exposing fewer than $3m$ of the
specified candidate endpoints per copy leaves the heights identical.
At budget $3m$ one family restores all $d$ and the other must exceed
the cap by $d$. Both succeed with unrestricted new neighbourhoods.
This separates a constrained cost question and leaves the general
Ramsey comparison intact.

## What is proved for actual noncolourable inputs?

| Class | Scope of full recovery |
| --- | --- |
| Uniform independent blowup of a vertex-minimal K₄-free edge-Ramsey seed, multiplicity at least two | Every route and every terminal signing. No smaller-cap induction. |
| Uniform blowup of any fixed such Ramsey seed, without minimality | All sufficiently large multiplicities, with an explicit test also for nonuniform sizes. |
| A cover by edge-disjoint vertex-minimal Ramsey cells containing every triangle internally | Under the additive trace budgets in Live §3. Tree-linked disjoint seeds realise arbitrary $d$ exactly. |
| A noncolourable core with the marked prism attachments in Switch | Four deletions per bundle using a compatible terminal colouring. |
| Weighted selector examples | Every route, either terminal side, the exact budget law above. |

These classes are special. Some have additive caps that make them
independently accessible to smaller-cap induction. In the minimal
seed with multiplicity one the uniform layer estimate alone misses
one vertex. The single-deletion problem with no favourable partition
or permitted trace exchange remains significant.

## Remaining Ramsey-relative step

For a first failing cap one may assume $n=M_3(C)+1$. For **every**
paid walk and good terminal signing, the pooled construction must then
give $D(C)=N$ if $d=1$, and more generally $N\le D(C)<N+d$.
Every valid mixed splice must exceed the old cap or fail a batch
inequality for each valid choice of the four subsets. Every safe
anchor must fail the sufficient test in Screen (1). For one deletion
even arbitrary old-edge deletions preserving the cap cannot lead to
an extendible or disconnected comparison, since a split could be
glued. These are simultaneous necessary conditions on a first
counterexample. It remains to contradict them or construct a more
general comparison. No proof forces all the debt to be recoverable
by a fixed repertoire of moves. The unrestricted K₄-containing case
is separate.

## Reproduction and Lean

Run **python3 -B RamseyRelative/Traces/check.py** from repository root.
[Checks.txt](Checks.txt) records all seven standard-library controls.
Small finite examples test the formulas directly. In particular the
cone control in the selector files is a fixed signing of a colourable
graph. The live conclusions use the general proofs and existence of
a Folkman seed, never an assumption about that small graph.

[Forced.lean](Forced.lean) is a standalone, **uncompiled** proof draft
for the logical parts of the prescribed-star test. There is no Lean
executable in this workspace. Instantiate the size functions in
`Forced.batch_iff` and `Forced.star_iff` by finite cardinality, bridge
the split predicate to a disjoint sum, prove the triangle conditions,
then take maxima on each exterior fibre for Joint (1). From there the
six tests reduce to the finite occupancy calculation in Switch. No
numerical endpoint, certificate or existing Lean import was changed.
