# Funding a common seed by clearing its supported pairs

The small-seed alternative of [PacketOwners](PacketOwners.md) gives
conditional deficits. Here their **sum** pays directly for a
smaller-cap graph. There is no shortage test on paths and no
requirement that the joint seed neighbourhood be safe. The cost left
over is a common vertex transversal of explicitly testable triangle
families. The conversion is conditional. Section 4 separates its
ingredients on one family approaching Ramsey order in ratio.

## 1. An order test

In a four-clique-free graph $G$ of order $n$ and safe rank $C$,
safety excludes triangles and edges with no common neighbour.
Take a nonempty safe seed $Y$ and an independent set $P$ outside
and anticomplete to it. Suppose every original safe set containing
$Y\cup B$, for $B\subseteq P$, has size at most
$$
                 C-a-\sum_{i\in B}h_i
$$
with nonnegative integral credits. Put $d=|Y|+a$.
For example one can take $a=\delta(Y)$ and $h_i=q$ in the
small-seed branch, with no need to reproduce its sampling argument.

Remove $Y$ and the set $D$ of points individually incompatible
with $Y$ (bare neighbours and tips of internal seed edges).
In the remaining graph $H$ protect every edge with an original tip
in $Y$. Call these edges targets. Let $Z$ be any further deletion
in $H$, possibly including labels. If the procedure below clears
all triangles containing targets in $H-Z$, there is a graph of
cap at most $C-d$ at net loss
$$
    K=|Y|+|D|-\sum_{i\in P}h_i+
           \sum_{z\in Z}(1+\mathbf1_{z\in P}h_z),                 \tag{1}
$$
where the extra term is zero off $P$. In particular
$K<\Delta_d(C)=M(C)-M(C-d)$ is a funded reduction.
Here $M(c)$ is maximum triangle-free order at independence at most
$c$. At a least failing cap, smaller-cap comparison actually requires
$K\ge\Delta_d(C)+n-M(C)$.

Indeed the procedure leaves every target bare and ensures every
intrinsically safe set $S$ can take $Y$ in $G$. Now replace each
surviving label by $1+h_i$ independent twins with the same current
neighbours. Four-clique exclusion persists by projection. A bare edge
stays bare on every lift, and each triangle lifts on all choices.
Project a safe selection to $S$ and let $B=S\cap P$. Its size before
projection is at most $|S|+\sum_{i\in B}h_i\le C-d$. This accounts
for all copies even when earlier steps changed their contacts.

## 2. A polynomial procedure with a unique remaining triangle family

Work with the current triangles, keeping targets throughout.
Call a triangle ordinary if none of its edges is a target.
At any vertex $v$, try erasing one unprotected spoke $vu$ of a
current triangle. Close the following implications starting with
$E(u)$. Here $E$ means erase a spoke and $I$ means keep it isolated
from all triangles at this step.

* For each current triangle $vij$, impose $I(i)\Rightarrow E(j)$.
* If $vij$ is ordinary and $ij$ has another current tip, impose
  $E(i)\Rightarrow I(j)$.

Use both orders of $i,j$. Reject if any spoke has both states or
a protected spoke must be erased. Otherwise erase precisely the
$E$ spokes and restart. Stop when no start succeeds.
Each search is reachability, and every successful step loses a
triangle. Untouched components need no choices.

No current bare edge is erased. A lost ordinary triangle has either
its opposite edge newly bare (no other tip), or a kept bare spoke by
the second rule. A lost triangle containing a target is **deferred**.
It still contains that edge, which must be bare at completion.
This distinction allows the procedure to start even when
[whole link components](ForcedSupports.md#5-repeating-the-comparison-at-every-vertex)
cannot be removed. If no target triangle remains, the bare edges
and triangles of the output thus prohibit every original conflict
inside the surviving vertices, as well as every target. Together
with $D$ this proves the assertion about $S\cup Y$. A run stopped
with supported targets has no such guarantee.

**Order independence.** Call a subfamily stable if every start on
its triangles fails using only that subfamily and the fixed target
flags. A stable subfamily survives any run on a larger family.
Otherwise at the first loss, start in the smaller family at a spoke
actually erased on a lost triangle there. Its closure is contained
in the successful larger closure, since second tips and all
implications in the smaller family persist in the larger one.
This contradicts stability. Thus the terminal family is the largest
stable subfamily. This concerns triangles, not the final edge set.

## 3. The exact remaining obstruction for this procedure

In $H$ take the vertex unions of all inclusion-minimal stable
subfamilies containing a target triangle. Give each vertex weight
one plus its label credit if any. Write $\tau$ for minimum hitting
weight, zero for an empty list. A preliminary deletion works exactly
when it hits every such union. An untouched stable family persists,
and every terminal failure after deletion contains a minimal one
with its original flags. Hence the minimum in (1) is exactly
$$
                  |Y|+|D|+\tau-\sum_{i\in P}h_i.                 \tag{2}
$$
Testing a given deletion does not require enumerating the unions.
There is no polynomial claim for choosing the cheapest deletion.
The test counts one physical deletion even for obstructions at
different seed vertices. For example with $|Y|+|D|\le\sum h_i$
a transversal of weight at most $2d-1$ already works by disjoint
union with $d$ edges.

There is a useful local description of the obstruction. At an
unprotected spoke of a target triangle in a stable family, an
erasure must propagate through an ordinary triangle with a second
tip on the opposite edge. Otherwise that single erasure succeeds.
Propagation must reach a protected erasure or two opposite states
at one spoke. In particular if exactly $ab$ is protected in $vab$,
both $va$ and $vb$ need ordinary continuations at $v$, through
distinct further vertices by four-clique exclusion. All these
requirements persist inside the *same* stable family. The criterion
does not assert impossibility of other constructions.

## 4. A funded separation with exact conditional deficits

Use $s$ independent seeds and $m\ge s$ disjoint icosahedra.
Assign each block to one seed, designating exactly one block per
seed rigid. In each block choose an edge $ab$ and join both ends
to its seed. Give each of the ten other vertices a private leaf.
In flexible blocks give $a$ a private leaf too. Use $p$ independent
labels, each assigned to one seed $x$, with every seed used. For each label $i$ add
$q$ internally disjoint private paths $x-z-w-i$ and a private
leaf at $i$. Join each such $z$ to **all other labels of the
same seed**. These extra edges are bare since $w$ sees only its
own label and $z$, and the labels and seeds are independent.
No other edges are used. One may add a disjoint
triangle-free Ramsey extremizer of cap $c$. All graphs are
four-clique-free. Put $b_0=pq$.

Each block contributes at most 12 by the pendant pairs and the
remaining vertices. Without its seed it attains 12 using the ten
leaves and both endpoints. With the seed it attains 11 in a rigid
block and 12 in a flexible one, using $b$ and all leaves.
Thus the rigid blocks exactly offset the chosen seeds. Each path
interior and each label-leaf pair contributes at most one.
Consequently
$$
           C=c+12m+b_0+p,\qquad \delta(Y\cup B)=q|B|
                        \quad(B\subseteq P).
$$
Indeed with every seed chosen the $z$ points are forbidden, and
precisely the requested labels need displace their $w$ points.
Choose leaves at all other labels. Even each individual label
belongs to a maximum without seeds by choosing $z$ along its own
paths and $w$ elsewhere.

In fact $Y$ is a smallest maximizer of the
[PacketOwners objective](PacketOwners.md#6-a-common-seed-or-a-linear-extension-score)
$q|U|-\delta(U)$ on $J=Y\cup P$. In a group without its seed
requested, requesting one label gives value $q$. Requesting at
least two forces both interior points out on every path of each
requested label, giving value at most zero. With its seed
requested the group gives $q$ regardless of the requested labels.
The groups add, so the optimum is $qs$ and needs at least $s$
requests. This tests the optimizing condition, without claiming
all the regional hypotheses of the sampling theorem.

Here $D$ consists of the $b_0$ points $z$. Removing $Y,D$ leaves
rank **still $C$** by taking all $w$, label leaves and full blocks.
The targets are the $m$ edges $ab$. A vertex deletion making
them absent or bare without contact changes costs at least $m$
more, one per block. Even after the copy credit this costs at
least $s+m$. In each block every original link on the icosahedron
is a pentagon, and every edge has two tips. Thus whole-component
peeling with second-tip requirements cannot even start there.

At either tip of $ab$ the pentagon minus the target edge is a
four-edge path. Erase spokes to the shore containing both endpoints
and keep the opposite shore. This is exactly the closure from one
endpoint before other changes. More generally no stable subfamily
can contain this target triangle. At its tip every ordinary
implication still uses that path, and the extra isolation implications
on $ab$ never fire from this start. There are no pins at the tip.
Thus $\tau=0$ and (2) gives
$$
                K=s+b_0-pq=s<\Delta_s(C)
$$
by $\Delta_s(C)\ge2s$. The output even attains cap $C-s$ by the
leaves, $b$ in each block, and all $w$ and label leaves with a
maximum of the extra component.

**Simultaneous scale.** One can have both $m,b_0>\Delta_s(C)$,
so neither paying for a target cover after copying nor clearing
without copying meets the requested price. Here are details to
avoid any regularity assumption on Ramsey jumps. For large $N$
take $s=\lfloor\sqrt{\log N}\rfloor$, $q=\lfloor\log N\rfloor$,
$m=\lfloor N/(\log N)^{1/4}\rfloor$, $p=\lfloor m/q\rfloor$
and $r=12m+b_0+p$. On $N\le C\le2N$, the mean of
$\Delta_j(C)$ is at most $jM(2N)/N$ by telescoping for $j=s,r$.
Choose a common $C$ within four times each bound and set $c=C-r$.
By [classical Ramsey growth](LayeredRecovery.md),
$\Delta_s(C)=O(N/\sqrt{\log N})$ and
$\Delta_r(C)=o(M(C))$. The order is $M(c)+O(r)$, hence approaches
$M(C)$ in ratio, strictly from below since $M(r)\gg r$.
These are controls only. They have cheap separations and give no
first-failure example. The missing step is an upper bound on
$|D|+\tau$ relative to the available credits and exact jump in an
actual first failure.

[Checks](target_rows.py) test projection, closure order, transversal
equivalence and the block and label calculations. No formal
verification or numerical endpoint is claimed.
