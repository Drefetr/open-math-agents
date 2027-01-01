# Shared targets need all their owners

A ticket which is not activated pays for every pair in its
bundle, including pairs shared with active tickets. Using this
once per bundle changes the endpoint argument of
[ClearingTriples](ClearingTriples.md). The same competing bundle
can now be excluded at the two ends **without** assuming that
bundles contain all targets induced by their endpoints.

There is also a comparison without any local link hypothesis.
At linear ticket count and linear opening cost, targets with at
least four owners alone cannot obstruct reduction. For matching
bundles three owners suffice. The proof uses the smaller-cap
comparison only and does not require regular Ramsey jumps.

## 1. The projection

Use the setting of [SelectiveTargets §1](SelectiveTargets.md).
In a four-clique-free opening $H$ with independent labels $I$
and $B$ tickets, every intrinsically safe $T$ satisfies
$$
             |T-I|+b(T\cap I)\le c=C-d,\qquad d\ge1.
$$
Safe means avoiding bare edges and triangles. The exterior $U$
of order $n-k_0$ has no remaining singleton blockers. The fixed
graph $O$ retains the forbidden bare pairs $F$ and all prescribed
guard triangles, including triangles with no target. Avoiding
these constraints gives the one-point property in each bundle
$P_i$ of target pairs. For each target $e$ put
$R(e)=\{i:e\in P_i\}$, nonempty. On drawing $A$ use
$$
        P(A)=\{e:R(e)\subseteq A\},\qquad J(A)=O\cup P(A).
$$
Pin only $P(A)$. This rule also applies with mixed bundles.
An unpinned edge required by $O$ stays in the initial graph.

After any deletion $Z$ and any local link clearing preserving
the guard constraints, if surviving pins are bare, then
$$
           s(\text{output})\le c-|A|,\qquad
           |\text{output}|=n-k_0-|Z|.                            \tag{1}
$$
Indeed in a safe output selection every target still present as
a pair of vertices has at least one inactive owner. Hit the live
pairs of each inactive bundle with one point if necessary. All
original triangles without targets were guarded. Thus all old
constraints are respected after these corrections, and all
labels can return together in $H$. Apply the ticket inequality.
This argument uses simultaneous corrections on the one selection.
The usual link step preserves the guards by replacing every lost
triangle by a bare spoke, never erasing a bare edge.

## 2. A multiplicity test without clearing

Suppose each bundle lies in one label neighbourhood. Write $m_r$
for the number of distinct targets with exactly $r$ owners.
For a uniform $s$-subset of the tickets, delete one endpoint per
pin, taking the physical union. At a first failure $n>M(C)$,
where $M$ is triangle-free Ramsey order, (1) implies
$$
 n-M(c-s)-k_0\le\sum_r m_r (s)_r/(B)_r.                         \tag{2}
$$
One can merge equal charges at a vertex or use a minimum vertex
cover in each draw. No test of link bipartiteness enters (2).

Each bundle has at most $c$ vertices since the whole neighbourhood
is safe in $H$. Its pair graph contains no four-cycle. Otherwise
the four cycle vertices lie in a triangle-free neighbourhood,
there are no diagonals, and all four sides are targets outside
$F$. They form a trace with two disjoint pairs of the bundle.
Counting two-edge paths by their endpoints gives
$\sum_v\binom{\deg(v)}2\le\binom c2$, hence by convexity
$$
       \sum_r r m_r=\sum_i |P_i|\le Bc(1+\sqrt{4c-3})/4
$$
for $c\ge1$. Matching bundles give $Bc/2$ instead.

From here on take $B=\Theta(C)$ and $k_0=O(C)$. Set
$s=\lceil K\sqrt{C\log C}\rceil$ with large fixed $K$ and
$\theta=s/B$. By disjoint union and [Ramsey growth](RankLoss.md),
$n-M(c-s)-k_0\ge M(s)-k_0=\Omega(C)$.
The contribution of $r\ge4$ is $O(\theta^4 C^{5/2})=o(C)$.
For matchings even $r\ge3$ contributes $O(\theta^3 C^2)=o(C)$.
Consequently in the matching case
$$
        m_1=\Omega(C^{3/2}/\sqrt{\log C})
        \quad\text{or}\quad m_2=\Omega(C^2/\log C)               \tag{3}
$$
in the sense that at least one lower bound holds at each
sufficiently large instance with uniform constants. In general
there is a third option $m_3=\Omega(C^{5/2}/\log^{3/2} C)$.
These tests persist after any further common $O(C)$ deletions
on restricting the lists to surviving edges. In particular
concentrating all low-multiplicity targets on $O(C)$ points fails.

### Disjoint witnesses inside every large ticket set

There is a stronger spatial conclusion. Prescribe **any** set
$W$ of at least $\epsilon C$ tickets for fixed $\epsilon>0$.
For matching bundles there are
$\Omega_\epsilon(C^2/\log^3 C)$ vertex-disjoint triangles in
$U$, each with a target whose entire owner set is in $W$ and
has size at most two. For general single-label bundles one gets
$\Omega_\epsilon(C^{3/2}/\log^2 C)$ such triangles with owner
sets of size at most three.

Indeed take a maximal packing of the stipulated triangles and
delete its $3t$ vertices. Draw $s=\lfloor\lambda |W|\rfloor$
tickets from $W$. Every surviving pin of low multiplicity is
already bare, since it has no surviving triangle even in $U$.
Delete one endpoint per remaining higher-multiplicity pin.
Thus for matchings
$$
 M(s)\le k_0+3t+\lambda^3 Bc/2.
$$
Take $\lambda=\delta/\log C$. The lower bound for $M(s)$ is
at least a constant depending on $\epsilon$ times
$\delta^2 C^2/\log^3 C$. Fix $\delta>0$ sufficiently small
so the cubic term absorbs at most half this lower bound.
In the general case use $O(\lambda^4 C^{5/2})$ instead and
$\lambda=\delta C^{-1/4}/\sqrt{\log C}$. The Ramsey term is
then at least a constant times $\delta^2 C^{3/2}/\log^2 C$,
again dominating the error for small fixed $\delta$. Both
dominate $k_0$.

The same orders hold with at most $\lceil T/C\rceil$ uses of
each ticket, where $T$ is the asserted scale without its
constant. Take a maximal packing under this extra condition.
If at least half of $W$ is saturated, counting all owners gives
$3t\ge |W|\lceil T/C\rceil/2$. Otherwise sample from the
unsaturated part, using $\epsilon/2$ in the proof. Maximality
again excludes every surviving low-multiplicity triangle with
all owners in that part. These simultaneous physical witnesses
control every owner of the designated target.

## 3. Sampling without repeating a label

Now give each bundle a single label, with $b_x$ bundles at $x$
equal to its ticket count. Require that every target tipped by
$x$ occurs in **at least one** of its bundles. This holds when
each label distributes its own blockers. Repetition is allowed.
It is stronger than merely covering the union of all blockers.

A draw may be restricted to one ticket per label without losing
the sampling scale. To see this let $L$ denote labels with
$b_x>\log^2 C$. They have $o(C)$ tickets in total in a first
failure. Indeed deleting their neighbourhoods from $U$ costs
at most $cB/\log^2 C$. Every intrinsic selection left may take
$L$ back in $H$, giving cap at most $c-b(L)$. Hence
$M(b(L))\le n-M(c-b(L))\le k_0+cB/\log^2 C$, proving the claim.
In fact any label class of total size $o(C/\log C)$ carries
$o(C)$ tickets by the same argument.

Independently at each remaining label choose each individual
ticket with probability $p=2s/B$, mutually exclusively, and
otherwise choose none. This is legal since $p\log^2 C=o(1)$.
The mean size is $(2-o(1))s$ and variance at most the mean.
Thus the draw reaches $s$ with probability $1-o(1)$. For any
list of mandatory tickets $Q$ the probability all occur is
zero for a repeated label or an excluded ticket, and $p^{|Q|}$
otherwise. In particular the charges of §2 at multiplicity at
least three still cost $o(C)$ in the matching case.

## 4. Two different competitors for free

Consider the full graph $J=O\cup\bigcup_i P_i$ and the endpoint
link components of [ClearingTriples §3](ClearingTriples.md).
Assume these components are bipartite and within each component
the spokes of any one bundle are on one shore. The second
assumption is automatic for matchings. As there, $D_x(y)$ lists
bundles on spokes at $x$ opposite $xy$ in the same link component.

For a pin $xy$ surviving in a triangle after exhaustive clearing,
there must be opposite pins at both ends. Pick owners $j,k$ of
these pins at $x,y$ respectively. All their owners were drawn.
No owner of $xy$ can be $j$ or $k$ by the shore condition.
Moreover **the labels of $j,k$ are distinct**. Otherwise they
are the same ticket, since the draw takes at most one per label.
Its label sees both $x,y$ and so owns $xy$ through some ticket.
All owners of $xy$ were drawn, forcing that ticket to be the
very same one, a contradiction. This is exactly where pinning
the union would fail.

Consequently for each target $xy$ we can charge one endpoint
for each possible set
$$
          R(xy)\cup\{j,k\},\qquad j\in D_x(y),\ k\in D_y(x)
$$
with all $r+2$ labels distinct, where $r=|R(xy)|$. Ignore
impossible draws. Delete charged points before clearing.
Components only shrink, so no terminal triangular pin survives.
For a sharper list use the full owner sets of the two competing
edges as well. At each point merge identical events.

Write $N_r$ for the number of distinct point and set entries
using the displayed lists with middle multiplicity $r$.
One may instead pay one endpoint per pin at any multiplicity.
For matching bundles, pay directly for $r\ge3$ and use the
lists for $r=1,2$. Then
$$
           p^3 N_1+p^4 N_2\ \ge\ \Omega(C).                      \tag{4}
$$
Indeed every draw of size at least $s$ must spend at least
$n-M(c-s)-k_0$ by (1). Take expectations, using §3 and
subtracting the $o(C)$ direct bill. Equivalently if the expected
bill is below the price times the success probability, some
draw gives a smaller-cap graph. With $D$ the maximum number of
incident bundles, $N_r\le m_r D^2$. Thus in the absence of
single-owner targets the required concentration becomes
$$
                      D=\Omega(\sqrt C/\log C),
$$
using $m_2\le Bc/4$. With single owners one recovers the
$C^{1/4}/\log^{3/4} C$ scale without the earlier two-end
compatibility assumption. Formula (2) still applies on odd links.
The remaining gap includes many private targets on complicated
links, and also high incidence in the bipartite case.

## 5. A family where the union rule stalls

Take $h\ge7$ cyclic rows of six vertices each. Coordinates are
$(r,a)$ modulo $(h,6)$. Within each row take the six-cycle and
the three diameters. Between rows add the following undirected
edges, specified by their forward steps:
$$
                         (1,1),(1,2),(2,2),(2,4).
$$
Give each row two independent labels seeing exactly that row,
each with two tickets. Each label uses the two alternating
matchings of the cycle as its bundles. Open all labels, taking
$F$ to be the diameters. Indeed no diameter has an exterior
tip, since the differences of the allowed offsets at a common
row distance never equal three. The row itself is bipartite.
Off the diameters the column modulo three is a proper colouring.
Thus the exterior is four-clique-free, and so is the labelled
graph. Each two edges of an alternating matching clash across
a diameter. Every inter-row edge belongs to a guard triangle
by taking two equal one-row steps to form a two-row step.
Thus $O$ consists of the diameters and inter-row edges. The
ticket bound holds for example at $c=7h$, since including a
label leaves at most three row points, and including neither
leaves at most six.

Draw the first matching at the first label of each row and the
other matching at the second. Pinning the union retains the
entire exterior. At every vertex $(r,a)$ the two horizontal
spokes are opposite in the same link component. In its link
there is a path from column $a-1$ of its own row through
$a+1,a+2$ of the next row to $a+1$ of its own row. All other
nonisolated link points are in this component. Indeed the
preceding row gives the reverse path and each two-row neighbour
is linked through the half-step. The three-colouring makes the
component bipartite. Thus no link step starts anywhere.
The new projection has no pins at all and (1) applies immediately.
This separates the two clearing tests on the same draw. There
is no claim of rank separation or first-failure order for this
control. [Checks](shared_targets.py) verify the construction
and the projection. The proofs above are on paper.
