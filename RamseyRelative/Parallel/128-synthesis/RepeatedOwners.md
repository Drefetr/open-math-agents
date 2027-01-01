# Repeated owners and the cost of testing each pair

Even when the incidence graph of the tickets is bipartite,
the common graph of [JointChoices](JointChoices.md) need not
exist. On one family, with **five targets per owner pair**,
feasibility is exactly a choice of one omitted colour per ticket
subject to shifted inequalities. This includes arbitrary rows,
not just the rows obtained from reference pairs.

We give a separate sufficient test which recovers all the sites
on the insoluble family at a prescribed Ramsey jump. Every block
of that family needs an omission for the individual-target test.
The direct test uses the contribution of the vertices supporting
the conflicts to the rank of the same selection.

## 1. A repeated list with an exact criterion

Take a bipartite graph on tickets. For each edge $ij$ make
five disjoint target pairs, used only by $i,j$. Use fresh
points across edges. At ticket $i$ these five pairs have local
colours
$$
                 (0,1),(1,2),(2,3),(3,4),(4,0).
$$
The colours at $j$ are the colours at $i$ plus a fixed shift
$\sigma_{ij}$ modulo five, with $\sigma_{ji}=-\sigma_{ij}$.
At each ticket two incident pair endpoints are adjacent
precisely for consecutive local colours. In particular the
target edges are present. The two endpoint rules agree on
an overlap. We assume that there are no further adjacencies
among these points. The resulting graph is triangle-free:
three pair indices meeting pairwise share a ticket by
bipartiteness, and its pentagon has no triangle. The same
argument works if some indices coincide.

Give every ticket two adjacent sites with independent rows
disjoint on site edges. Use a triangle-free site graph. Demand
that for each target every independent choice of one site of
each owner sees at least one endpoint in its combined rows.
Then the test is feasible exactly when there are colours $p_i$
with
$$
                       p_j\ne p_i+\sigma_{ij}                   \tag{1}
$$
on every ticket edge. Necessity also holds in any larger system
retaining the indicated adjacencies and demands.

**Necessity.** Within a ticket each row uses at most two local
colours, since these colours are independent on the pentagon.
Thus at least one whole colour $p_i$ is absent from both rows.
We prove that adjacent tickets cannot omit the same colour
in common coordinates.

Suppose they both omit $c$. Put $w=c+1$. On the shared pair
of colours $c,w$ the only point any site can see is its
$w$-point. At each owner at most one site sees that point.
Both owners must have such a site: otherwise all choices at
one owner and at least one at the other miss, requiring a
triangle of sites. Call the seeing sites good. The two other
sites must be adjacent, so neither good site can be adjacent
to the other owner's remaining site. The good sites themselves
share a row point and hence are nonadjacent too.

On the shared pair of colours $c,w-2$, each good site must
see its $w-2$ point. Otherwise both sites of the other owner
would have to see that same point, contradicting disjointness.
Now each good row contains colours $w,w-2$. Neither can see
$w+1$ or $w+2$, by adjacency to $w$ or $w-2$ respectively
modulo five. The two good sites together miss the pair of
those colours, a contradiction.

**Sufficiency.** Give ticket $i$ two rows with allowed local
colours $p_i+1,p_i+3$ and $p_i+2,p_i+4$ respectively.
Install the complete bipartite graph between the first and
second sites of all tickets. For each target assign one end
to a first site of an owner and the other to a second site
of an owner, possibly the same owner. This is possible:
for a consecutive pair avoiding an owner's omission, that
owner alone supplies both colours. Otherwise the two distinct
omissions are its two ends. The remaining permitted points at
the respective owners are at offsets $1$ and $4$ in the
appropriate local cyclic order. Use **only** the assignments
made, so that no physical point belongs to rows on both shores.
Every assignment is to an independent row and the demands
hold. This proves (1).

The recovery rule in this proof has a useful general version.
Fix two shore names. For each target, choose a bijection from
its ends to the shores. At each end choose one owner to receive
it on that shore. If repeated points always go to the same
shore and every receiving row is independent, the complete
bipartite installation works for arbitrary owner sets. Indeed
a nonempty independent choice lies on one shore. If it
represents every owner of a target then it sees that shore's
assigned point. For prescribed end-to-shore assignments and
at most two owners per target, the remaining assignment is
2-SAT: one bit per endpoint occurrence chooses the owner,
and two adjacent exterior points cannot go to the same row.
Prescribed singleton choices give units. This test needs no
bound on repetition or ticket degree.

## 2. A fixed obstruction with an arbitrary number of main tickets

Use five right tickets, indexed by $k$ modulo five. Every left
ticket sees all five. Write $y_k$ for the right omitted colours
and write the inequalities at a left ticket as
$x\ne y_k+s_k$. The main left tickets all have zero shifts.
Thus they fail precisely when $y$ is a permutation.

For each nonpermutation vector $z$ modulo common translation
(use $z_0=0$), give one auxiliary left ticket shifts
$s_k=\pi_k-z_k$ for a permutation $\pi$ chosen below. At
$y=z+$ constant that ticket is impossible. Consequently the
whole block with any positive number of main tickets fails.

The auxiliary subsystem alone can be made feasible. Choose
$\pi$ so that $\pi_k+k-z_k$ repeats a value. Indeed $k-z_k$
is nonconstant. Choose two coordinates with different values
and assign two different permutation entries cancelling their
difference, then fill the other entries arbitrarily. Now
$y_k=k$ works for every auxiliary ticket. Thus the failure
really uses a main ticket. There are $5^4-4!=601$ auxiliary
tickets, independent of cap. The formula proves the obstruction
without enumerating assignments or searching for a bad graph.

## 3. An exact alternative using directed contacts

Take any four-clique-free exterior $U$. Choose at most $B$
distinct tails $x\in U$. At each tail freely prescribe a set
$P_x\subseteq U-\{x\}$ independent in $U$. Draw arcs from
$x$ to $P_x$. These **need not be old edges**. Let $\rho$
be the largest intrinsic safe size in $U$ subject also to
containing no whole arc. Keep all witnesses frozen in $U$.

Install $B$ disjoint site edges with rows $\{x\},P_x$ on the
edge for $x$, using empty rows on any surplus edges.
Then the exact output rank is
$$
                           B+\rho.                              \tag{2a}
$$
Indeed all new edges are bare. In an exterior selection $S$
an edge of sites loses both choices precisely when its tail
and some head are selected. Delete these disabled tails from
$S$. This costs exactly the number of lost choices because
the tails are distinct, leaves a safe set with no whole arc,
and proves the upper bound. Conversely any arc-free safe
selection can take one site per edge. Equivalently a test at
cap $c$ asks that every safe $(c-B+1)$-set in $U$ contain
an arc. It does **not** ask that every supported target pair
be an arc. No restriction to the old ticket lists is needed.

At a first failure with $c<C$ and $k-2B<n-M(c)$, every such
arc system leaves a safe $(c-B+1)$-set in the original
exterior. In particular this conclusion holds after adapting
the rows to that exterior. There is a competing direct test:
deleting just the tails gives rank at most $\rho$, since an
intrinsic survivor is safe in $U$ and contains no arc. Thus
when $k+\#\mathrm{tails}<n-M(c-B)$ this deeper comparison
already pays if (2a) does. In particular **for all sufficiently
large $B$ the tail deletion dominates whenever the installation
pays**, since
$$
 k+\#\mathrm{tails}\le k-2B+3B
 < n-M(c)+3B\le n-M(c-B)
$$
by disjoint union and $M(B)\ge3B$ eventually. This also
applies to the family below. The separation concerns recovery
at the prescribed cap only. An order gain beyond this comparison
requires a construction outside the distinct-tail rule, for
example rows whose simultaneous failures cannot be disabled
by deleting one fixed point per site pair.

### Dominance for arbitrary site graphs

The same screen applies even outside the distinct-tail rule.
Suppose an installation on the unchanged exterior adds $m'$
sites with triangle-free site graph and capacity at most $c$,
and no triangle meets a site. For any independent site set $I$
let $W$ be the **union** of its exterior rows. After physically
deleting $W$ from $U$, every intrinsic survivor can take all
of $I$ in the installation. Its rank is at most $c-|I|$.
If the installation pays and
$$
               m'+|W|\le M(c)-M(c-|I|),
$$
this direct reduction pays too. Thus in looking for genuinely
additional recovery one may discard every design having even
one such set, for example a shore of a complete bipartite
installation whose contact union is too small. This uses the
actual row union and holds without an assignment of tickets.

### A core and an exterior bound

Let $U$ be a four-clique-free exterior, and $V$ a set of $m$
points in it inducing a triangle-free graph $D$. Suppose for
every intrinsic safe $S$ of $U$,
$$
                   |S|\le p+|S\cap V|.                          \tag{2}
$$
For example, $p$ disjoint bare edges covering the complement
suffice. Assume $B\ge m$. Install $B$ disjoint edges of sites,
one per core point plus $B-m$ more. At core point $x$ use
the rows $\{x\}$ and $N_D(x)$, and use empty rows for extra
edges. All new edges are bare and all old witnesses survive.
For $W=S\cap V$, each nonisolated point of $D[W]$ disables
both sites of its edge. This gives the bound
$$
           |S|+\#\text{selected sites}
              \le p+B+|\operatorname{Iso}(D[W])|
              \le p+B+\alpha(D).                               \tag{3}
$$
Here $\operatorname{Iso}$ denotes the isolated vertices.
More generally the exact test with these rows at cap $c$ is
$$
       \max_S\big(|S-V|+|\operatorname{Iso}(D[S\cap V])|\big)
                        \le c-B.                               \tag{4}
$$
By (2a) the maximum on the left equals the largest safe
order subject to having independent core intersection.
This calculation neither
changes the target assignments nor asks which of the old
pairs is live. If the original opening costs $k$ from order
$n$, the net loss is $k-2B$. At a first failure of cap $C$,
$n>M(C)$, a successful test at $c<C$ therefore forces
$k-2B\ge n-M(c)$ by the smaller-cap comparison.

## 4. Combining the tests on the same input

Let $D$ be a triangle-free extremizer of order $m=M(a)$ at
independence $a$, with $a$ growing. There are no isolates by
disjoint union with an edge at cap $a-1$. Partition the core
into $g=\lceil a/\sqrt{\log a}\rceil$ nonempty independent
sets. This is possible for large $a$: any triangle-free graph
on $t$ points has an independent set of size
$\Omega(\sqrt{t\log t})$ by a large neighbourhood or the
[elementary maximum-degree estimate](GroupedCentres.md#2-a-sum-over-scales).
Greedy removal in dyadic size ranges takes
$O(\sqrt{m/\log m})=O(a/\log a)$ sets by
[Ramsey growth](RankLoss.md). Subdivide as needed.

Use one disjoint block of §2 per part. Its main tickets are
the points of that part, one per point. Give each ticket its
own independent label. There are $B=m+606g$ tickets. Put in
all the pair vertices and edges of §1. Use the same local
coordinates at both owners of each main incidence (zero shift).
Each label sees exactly its incident pair endpoints and, for
main $x$, also $x$ and $N_D(x)$.

For each main $x$, on each incidence designate active endpoints
of the five pairs with colours $1,1,2,4,4$ respectively.
Join the active ends of colours one and four to $x$, and of
colour two to all of $N_D(x)$. Give every pair endpoint a
private leaf. Add one private tip on each designated target
pair (all five pairs of every incidence), and one tip seeing
the closed core neighbourhood of each $x$. Give every tip
a private leaf. No further edges are present. Let $p$ be the
number of leaf edges.

### Witness check

The graph on core and pair endpoints is triangle-free. The
only possible new triangle would use a pair endpoint seeing
adjacent core points, or adjacent pair endpoints seeing a
common core point. The first is impossible. At one main
label the active colours seeing the same core set are
nonconsecutive. At a right ticket, two distinct main labels
belong to the same independent part. Their own points are
distinct and neither is a core neighbour of the other. The
only remaining possible common core contacts are between
two active ends of colour two, which are nonadjacent.
Auxiliary pair endpoints see no core points. All label and
tip neighbourhoods are consequently triangle-free, proving
four-clique exclusion.

On opening the labels, all edges between different designated
pairs and from those pairs into the core become bare. Core
edges and designated pairs retain tips. No label contact was
bare. The supported targets are exactly the designated pairs
and the core edges, each owned by its two endpoint labels
(for a designated pair, its two incident labels). Within each
ticket disjoint designated pairs clash by a newly bare edge,
since any two pentagon edges have a crossing adjacency.
Each designated pair at a main label clashes with every
core spoke by the active end. Thus the four-point bundle
test holds, even on the repeated lists.

### Price

The labelled cap is exactly $c_0=p+B+a$. At most one point
per leaf edge is selected, and each nonisolated selected core
point excludes its own label. All leaves, all labels and a
maximum independent core set give equality. The exterior has
rank exactly $p+m$, attained by all leaves and all core points.
Each designated pair can be selected with its supporting tip
present in the graph, for instance with all leaves except the
two at its ends and no core. Individual targets need not be
essential for the cap. This is the reason a demand-by-demand
certificate can overcharge.

By (3) we recover $2B$ sites at $c_0$. In contrast, for the
fixed assignment the individual-target test of JointChoices
with two choices per represented ticket must leave at least
one ticket unrepresented in **each** block. The necessity
proof works even for arbitrary larger rows and arbitrary
additional site edges. This bounds the number of sites in
that test by $2(B-g)$, including when some tickets are
permanently omitted from corrections. No claim is made
against reassigning the bundles or using the actual rank
test from the outset.

### At a single prescribed jump

Along an unbounded sequence of $a$ we have
$M(a+606g)<3M(a)/2$. Otherwise iterating the reverse
inequality from a large starting point multiplies $M$ by
at least $3/2$ per step, while the arguments grow by factors
tending to one, contradicting the quadratic upper bound.
Any disjoint triangle-free addition at cap $c_0$ therefore
gives fewer than $3m/2$ points on this sequence.

For such $a$ choose $C$ sufficiently large and adjoin
$K_{u-1,u}$ and triangle-free Ramsey padding of cap $C-c_0-u$,
where
$$
                  u=M(C)-M(C-1)+B-g.
$$
The [telescoping choice](CentreReturns.md#separation-at-a-prescribed-ramsey-jump)
ensures that this is possible and the input approaches
$M(C)$ in ratio from below. Indeed the component has order
$2p+B+m=O(m)$, less than $M(c_0)$ eventually. Open the seed
on the larger shore with its neighbours and remove the labels,
leaving $u-1$ isolates besides the component exterior and padding.
At cap $C-1$ the common physical cost is $u+B$. Thus (3)
loses $\Delta_1(C)-g$ and the individual-target test loses
at least $\Delta_1(C)+g$, with $\Delta_1(C)=M(C)-M(C-1)$.
The disjoint addition also exceeds the jump for large $a$.
This compares one opening and output depth.

The unresolved issue is to fund (4), or another joint rank
bound, on an actual first failure without assuming the leaf
budget of the control. [Checks](repeated_owners.py) exercise
the colour rule, construction and rank test. These are paper
proofs, not an order threshold.
