# One-sided payment forces a product of exchanges

Both alternatives obstructing the product in
[TriggerMerges](TriggerMerges.md) can be handled. Rebuild after
charging a whole offending block to the original payment. Merge
only through **nonfree** entrants. Repeated free names are controlled
by testing two blocks at a time, keeping a real triangle tip.
There is no hypothesis about star size, link width or the number
of repetitions.

## 1. Statement

In one four-clique-free graph of safe rank $C$, freeze the original
bare edges and triangles. Let $R$ be a maximum and $T$ a disjoint
safe set of size $C-d$. Set
$$
 h=\max_{Y\subseteq T}\left(|T-Y|-
     \max\{|A|:A\subseteq R,\ A\cup Y\text{ safe}\}\right)_+ .
$$
Thus $T-D$ can be completed by at least $|D|-h$ points of $R$
for **every** $D\subseteq T$. Only this direction is assumed.

For integers $b,H\ge1$ and $0<p,q\le1$ put
$$
 f=(4b+1)(h+d),\qquad K=f/p+4Cp.
$$
There are disjoint nonempty $T_i\subseteq T$, disjoint
$R_i\subseteq R$ and $|T_i|=|R_i|\le2bH$ such that **every**
union choosing one side per index is safe. Their common deficit
$s=C-\sum_i |T_i|$ satisfies
$$
 \boxed{s\le d+C/b+(f+2K+d+\sqrt{8Cd})/q+4Cq+4bC/(H+1).}                    \tag{1}
$$
In particular for $h+d=O(C^{1-\epsilon})$, $0<\epsilon\le1$,
there are switches covering $C-O(C^{1-\epsilon/5})$ positions
with component size $O(C^{3\epsilon/5})$. Take
$b=\lceil C^{\epsilon/5}\rceil$, $p=1/b^2$, $q=1/b$, $H=b^2$.
One can use a smaller positive exponent throughout for smaller
components. More generally $h+d=o(C)$ suffices for $s=o(C)$
by taking $b$ tending to infinity slowly with
$b^4(h+d)=o(C)$, $b^3=o(C)$.

## 2. A restart paid by the original banks

Keep a set $Z$ of spent recipient points, initially empty. Work
on $U=R-Z$. A point $r\in U$ is free if $T+r$ is safe. Otherwise
its blockers on $T$ are bare singletons and pairs making a triangle
with $r$. Say a block of $T$ triggers a nonfree $r$ if it hits
every blocker of $r$. Free points never trigger a merge here.

Start with singletons. While two blocks of size less than $b$
trigger the same point, merge them and reserve that point for
their union. No later merge can reuse it. Every blocker of the
point met both children, hence is a pair inside their union.
Each final block $B$ has size $j<2b$ and $j-1$ distinct reservations
$P_B$, each triggered by $B$ and forced out of the recipient by
retaining $B$. Reservations are disjoint across blocks.

Inspect **all** pairs in $U-P_B$ making triangles with points of
$B$. If two such pairs are disjoint, spend their four ends and
$P_B$ by adding them to $Z$. Restart from singletons on the same
$T$ and the reduced recipient. The tips may even coincide.

Each restart on $j$ points forces $j+1$ omissions on disjoint
recipient supports. At any stage let $Y$ be the union of all blocks
causing restarts. Retaining $Y$ forces at least $\sum(j+1)$
omissions in the original $R$, whereas the definition of $h$
allows at most $|Y|+d+h$. Since $|Y|\le\sum j$, there are at
most $d+h$ restarts. In particular
$$
 |Z|\le(2b+2)(d+h)\le4b(d+h).
$$
This counts even a last restart. Repeated use of a source point
only improves the bound. No payment hypothesis on the reduced
recipient is needed.

At termination each inspected list is empty or has a common
point, since $G[R]$ is triangle-free. Fix such a point $c_B$
for each nonempty list. In particular, if a pair of **free**
points has a tip in $B$, the pair contains $c_B$, which is then
free. Call $c_B$ the name of $B$ if it is free, and otherwise
give $B$ no name. Empty lists have no name.

## 3. One bound for arbitrary sampled deficient blocks

Keep all reservations. Blocks of size at least $b$ have one
vacancy each. In each smaller block add a further nonfree trigger
if possible. These choices cannot use another block's reservation
and are disjoint by termination of the merges. Call the remaining
small blocks deficient. Each triggers precisely its own $j-1$
reservations.

For each nonfree $r\in U$ record at most four unordered pairs
of distinct deficient blocks. Fix a blocker of $r$ on $T$.
For each deficient block meeting it but not triggering $r$, fix
a further blocker missing that block. Record the block together
with each deficient block meeting the further blocker. This uses
at most two choices twice. For any collection $J$ of deficient
blocks let $e(J)$ count records inside $J$ with multiplicity
across entrants. Use $D=\bigcup_{B\in J}B$. If $r$ enters a
completion of $T-D$ without being triggered by a member of $J$,
both indicated blockers must have been hit, giving a record in $J$.

Take a largest completion $A\subseteq R$ of $T-D$. Among free
points of $A\cap U$ count the distinct names of $J$ actually
present, say $v$. All remaining free points there can accompany
the full $T$ together. A triangle with two of them would need
a tip in $D$ by safety of the completion and would use a name
we removed. Thus at most $d$ such points remain. Counting gives
$$
 |D|-h\le |A|\le |Z|+|D|-|J|+e(J)+v+d,\qquad
                       |J|-v\le f+e(J).                          \tag{2}
$$
The quantity $v$ is evaluated in one actual completion after
all sampled omissions have been made.

In particular for any independent sampling of individual blocks
at rate $q$, the expected record count is at most $4Cq^2$.

## 4. Why repeated names cannot account for many vacancies

Let $W$ consist of free points naming at least two deficient
blocks. On $W$ put an edge for each pair forming a triangle with
some point of $T$, choosing one actual tip per edge. This graph
has independence number at most $d$, since an independent set
could join $T$.

For each edge $xy$ with tip $t$, choose a deficient block named
$x$ and another named $y$, **neither containing $t$**. Repetition
makes this possible, since a single point belongs to only one
block. If their pair was recorded in §3 call the edge covered.
There are at most $4C$ covered edges because a recorded block
pair determines its names.

Take a maximal matching of uncovered edges, of size $m$.
The chosen pairs of blocks for its edges are disjoint as lists
of blocks, since the matching uses distinct names. Sample each
matching edge independently with probability $p$ and use both
its blocks in $J$ when sampled. Every record that can occur now
requires two different sampled edges. Thus
$\mathbb E e(J)\le4Cp^2$ still.

Every sampled edge retains its tip. Indeed the block containing
the tip has the free edge in its inspected list, so its name must
be one of that edge's two ends. Its own chosen blocks avoided
the tip and every other matching edge uses different names.
Thus at least one distinct name per sampled edge is absent from
the same completion, and $|J|-v$ is at least the sample size.
By (2), $mp\le f+4Cp^2$, giving $m\le K$.

After removing matching endpoints, the $z$ remaining vertices
span only covered edges. The random-order independence bound
gives $z^2\le d(z+8C)$, including $d=0$ by emptiness. Therefore
$$
                     |W|\le 2K+d+\sqrt{8Cd}.                     \tag{3}
$$

This bounds names, which might still be used many times. Sample
all deficient blocks independently at rate $q$. Names of multiplicity
one contribute at most the number of their sampled blocks, while
repeated names contribute at most $|W|$ in total. If $l$ blocks
are nameless or have a repeated name, (2) implies
$$
                         ql\le f+4Cq^2+|W|.                       \tag{4}
$$
Fill the vacancy of every uniquely named deficient block with
its own free name. All assignments are disjoint. At most $C/b+l$
vacancies remain, including the large blocks.

## 5. From assigned points to all joint choices

Discard one source point per remaining vacancy, keeping the two
options in each block equal in size. Omit empty blocks.
For each block whose common point $c_B$ is assigned to a different
block draw an arc to that block. There is at most one such arc.
Choose the original points or the assigned entrants consistently
on each weak component. A conflict with one entrant cannot occur
since its trigger block has switched, or the entrant was free.
A triangle with two entrants and an original tip from $B$ uses
two points outside $P_B$ because $B$ has not switched. Their pair
must contain $c_B$, which cannot have entered from $B$ or from
a block in the same state as $B$. Both pure shores are safe.

To limit component size, delete a vertex of each cycle in any
component of more than $H$ blocks, costing at most $C/(H+1)$
blocks since outdegree is at most one. In each remaining oversized
tree root arbitrarily and delete a deepest vertex with current
subtree size greater than $H$, setting aside its child subtrees.
This costs at most another $C/(H+1)$ blocks by disjoint charging.
Surviving arcs still suffice, since no deleted block supplies an
entrant. Each discarded block costs at most $2b$ points. Combining
(3) and (4) proves (1).

## 6. Consequences and scope

This is a product between the actual two banks, with no assumption
on the order of the graph. For instance the half-size obstruction
in [ExchangeBlocks §4](ExchangeBlocks.md) cannot defeat grouping,
even if its links are changed while preserving the hypotheses.

At least-failure order $n>M(C)$ fix $R$ before choosing a largest
intrinsic safe $T$ in the complement. It is originally safe.
By [smaller-cap comparison](RankLoss.md),
$d=O(\sqrt{C\log C})$. Thus for each fixed $0<\epsilon<1/2$ either
there is a payment above $C^{1-\epsilon}$ from a subset of this
$T$ into $R$, or the stated product exists. In the product case
for $j2^k\log C=o(C^{\epsilon/5})$, a common exclusion of $o(n)$
outsiders prevents **every** group of at most $j$ from forcing
profit by specifying at most $k$ component states. Indeed on
uniform independent bits each such group wins with probability
at least $2^{-k}$, while on any row a disjoint mutually anticomplete
list can win at most $s$ times by simultaneous insertion. Exclude
the closed neighbourhoods of a maximal such list at cost at most
$j(C+1)2^ks$, using neighbourhood safety. Profit means increasing
the row size by exchanging some row members for group members.
As in [ExchangeBlocks §3](ExchangeBlocks.md) we can then take the
[physical record packing](RecordSplits.md) afresh on that exterior.

Neither outcome yet gives a cap-preserving order gain. The proof
supplies a single large product for the low-payment case and
removes the two extra structural exceptions in
[TriggerMerges](TriggerMerges.md). It does not give a product of
single-vertex swaps or bound incoming payments on other pairs.
[Finite checks](exchange_product.py) test the construction and
the use of common completions.
