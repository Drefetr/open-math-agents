# Recovering order with sparse activation of shared contacts

The two-user restriction in [PairedTips](PairedTips.md) can be
removed on a large class of openings. A single supported edge can
have a growing number of users, even a small positive fraction of
the packet for a prescribed gain. The number of requests in conflict
at **one point of the output** matters. The proof chooses the
site graph and the requests together.

There is a cost to insisting on the full Ramsey extremizer as the
template. At one fixed opening in §4 every partition into such
templates loses, even with general endpoint choices, nonuniform
credits and a common deletion. A sparser construction at the same
opening lowers cap by one and increases order. This is a separation
of constructions on graphs below first-failure order.

## 1. A recovery theorem

Use an actual cleared graph $H$ from [PacketBlocks](PacketBlocks.md),
with physical loss $k$ from the original order $n$, and independent
surviving labels $I$ of size $l$. Safety forbids triangles and edges
with no tip. Assume $H$ is four-clique-free and
$$
                 |S|+q|S\cap I|\le C-d                           \tag{1}
$$
for every intrinsically safe $S$ in $H$, with integers $q\ge0$ and
$1\le d\le C$. Write $V=V(H)-I$. We first give a concrete hypothesis.

* On the union of the label neighbourhoods, in the induced graph,
  the bare neighbours are private isolates. The remaining graph
  is bipartite, with components of arbitrary size.
* For each such component $B$, form its user set $U_B$ of labels
  seeing a point of $B$. There are at most $l^a$ **distinct**
  user sets, for a fixed $a>0$.

For every fixed integer $A\ge2$ there is $\epsilon(A,a)>0$ such
that if $\max_B |U_B|\le\epsilon l$, then for all sufficiently
large $l$ one can achieve cap at most $C-d$ at loss
$$
                       K\le k+l-(q+1)Al.                         \tag{2}
$$
In particular for $k=O((q+1)l)$ and maximum user count $o(l)$
we get **negative** loss. If $\max_B |U_B|\le l^{1-\eta}$ for
fixed $\eta>0$, the multiplier $A$ in (2) can grow as a positive
power of $l$. These statements also apply after any further
common paid deletion, using its actual graph and total bill.

Here is the decoding rule. Use a triangle-free graph $Q$ of
sites with nonempty requests $D_s\subseteq I$ such that
$$
 \left|\bigcup_{s\in J}D_s\right|\ge |J|
                  \qquad(J\text{ independent in }Q).             \tag{3}
$$
Adjacent requests must be disjoint. For every distinct user set
$U$ require that the sites with $D_s\cap U\ne\varnothing$ induce
a bipartite graph. Two-colour those sites separately for each $U$.
Use the colour at a site to choose one entire shore of every
component with that user set when active. Add the bare neighbours
of the requested labels. Each resulting row is independent and
adjacent rows are disjoint. Every triangle through a requested
label has its opposite edge hit, even if the label sees only part
of a component.

Remove $I$ and install $q+1$ copies of $Q$, with no edges between
copies, using these rows. All new edges are bare. The exterior
part of a safe selection is safe in $H$ and can take the union
of all requests of the selected sites. Within each copy (3)
charges at most one site per distinct requested name. Thus (1)
pays for the whole selection. The output is four-clique-free and
its loss is $k+l-(q+1)|Q|$. Any loss strictly below
$\Delta_d(C)=M(C)-M(C-d)$ is a funded reduction, where $M(j)$
is maximum triangle-free order at independence at most $j$.

## 2. A general form allowing arbitrary private links

In fact it suffices to have the following rule for a random request
of $r$ independent uniform label draws with replacement, ignoring
duplicates. Here $r$ is specified below. Some requests may be
rejected, with probability $\beta$. For each accepted request
there is a row for each setting of some binary choices. Require
that every such row is safe in $H$, and that a selection of
exterior vertices avoiding its isolates and taking no whole row
edge can take all requested labels in $H$ if originally safe.
A full single-label neighbourhood has this property, regardless
of odd cycles in its link.

For two independent requests allow an exceptional event of
probability $\gamma$ (including intersections of the requests).
Off this event, if both are accepted, the two rows must be
disjoint provided the settings are opposite on a prescribed
list of shared choices. For each choice $j$ whether opposition
is required must be a symmetric function of the two requests.
Write $p_j$ for its unconditional probability, taking the list
empty on rejection or exception. Identical opposition predicates
can be merged by using the same bit. Assume at most $l^a$
distinct predicates.

For fixed $A$ the same conclusion holds if $\beta,\gamma$ and
$\max p_j$ are sufficiently small constants depending on $A,a$.
No pairwise independence of the predicates is required. Use the
explicit sufficient bounds in §3. The proof of the cap is the
same. An old bare edge cannot acquire a site tip, a row isolate
gives a bare contact, and an edge within the row cannot accompany
the site. An independent label set has no joint forbidden clique
that uses two labels.

For instance on a part of the exterior anticomplete to the
bipartite components one may keep full neighbourhoods on
arbitrary links. Reject a request if their union there contains
a triangle, a bare edge or an edge incident to a required bare
neighbour. Declare an exception if two such unions overlap.
Only the frequencies of these events enter the bound. In §1
there is no rejection, $\gamma\le r^2/l$, and for each distinct
$U$ the opposition probability is at most $(r|U|/l)^2$.

## 3. Choosing the graph and all requests simultaneously

Set $N=2Al$, $h=\lfloor l/2\rfloor$, and choose
$$
 r=\lceil\log_2(128 e^2 A)\rceil+2,\qquad
 D=100 A\log(8eA).
$$
Use a random graph on $N$ sites with edge probability $D/N$,
independent of all requests. For large $l$ the probability
of an independent $(h+1)$-set is at most
$$
 \binom N{h+1}\exp\left(-D\binom{h+1}{2}/N\right)=o(1).
$$
Ignoring graph edges altogether, the probability of any violation
of (3) on at most $h$ sites is bounded by
$$
 \sum_{b=1}^h \binom Nb\binom lb(b/l)^{rb}
 \le \sum_{b=1}^h [2e^2 A(b/l)^{r-2}]^b <1/32.
$$
A deficient union fits in a $b$-set of labels, so the overcount
is harmless. Both properties pass to induced subgraphs.

For each predicate take the subgraph consisting of edges requiring
its opposition. We want these graphs bipartite at the same time.
Fix an integer $g\ge3$. Delete one site per cycle of length at most
$g$ in the whole graph. For each predicate delete one site per
longer odd cycle in its subgraph. Also delete rejected sites and
one endpoint per exceptional edge. All lists are taken before the
deletions. The expected number removed is at most
$$
 N\beta+ND\gamma/2+
 \sum_{b=3}^{g}D^b+
 \sum_j\sum_{b=g+1}^{N} D^b p_j^{\lfloor b/2\rfloor}.             \tag{4}
$$
Indeed a cycle of length $b$ contains $\lfloor b/2\rfloor$
vertex-disjoint edges. The predicates on those edges depend
on disjoint requests. This avoids assuming independence around
a cycle. The count can include even cycles, and no physical
host vertex is charged for discarding a proposed site.

If (4) is at most $N/8$, Markov's inequality and the two previous
bounds give one outcome with at least $N/2$ survivors satisfying
all requirements. Two-colour each remaining predicate graph
separately. This is consistent at every site because the rule
accepts all settings there. In the case of §1 one can colour
the full induced activation graphs by counting all their edges,
including exceptional edges, in the cycle estimate.

For fixed $A$ take $g=\lfloor\log l/(3\log D)\rfloor$.
The short-cycle cost is $O(l^{1/3})$. For $p=\max_j p_j$,
the last sum is at most
$$
 l^a D\sum_{b>g}(D\sqrt p)^{b-1}.
$$
This is $o(1)$ if $D\sqrt p\le D^{-6(a+1)}$. Taking
$\beta\le1/32$ and $\gamma\le1/(16D)$ suffices for large $l$.
In particular one may take $\epsilon=D^{-6(a+1)}/(Dr)$ in §1.

For the polynomial assertion take a fixed integer
$g>4(a+2)/\eta+3$, and $A=\lfloor l^\xi\rfloor$ with
$0<\xi<\min(1/(3g),\eta/4,1/4)$. Now $r=O(\log l)$,
$D=l^{\xi+o(1)}$, and $D\sqrt p\le l^{-\eta/2}$ for large $l$.
The last two sums in (4) are respectively $o(N)$ and $o(1)$,
while $D\gamma=o(1)$ in §1. The independent-set and request
estimates above still hold. This proves (2) in both regimes.

**First-failure consequence.** At a least failure with
$k\le K_0(q+1)l$, take $A>K_0+1$. Under the other hypotheses
of §1 some component must involve more than $\epsilon l$ labels.
Equivalently, even a common deletion costing $O((q+1)l)$ cannot
reduce every such component to sublinear user count while making
the bare contacts private isolates. At the singleton optimizer
scale of [PacketOwners §6](PacketOwners.md), $ql=\Theta(C)$ and
the original opening can cost at most $C+1$ by taking the closed
neighbourhood of the seed. The polynomial count of distinct user
sets is automatic there since maximum degree is at most $C$.
Neither the private bare contacts nor the component hypotheses
have been proved in general.

## 4. Why the full Ramsey templates can lose

We compare at **one fixed opening**. Allow arbitrary grouping
and repetition of tickets, arbitrary additional common exterior
deletions, and the choice of the full nonlabel templates of
[PacketBlocks](PacketBlocks.md) or isolated single requests.
Require the contact test of [PairedTips §2](PairedTips.md):
adjacent rows are disjoint, and each site hits every requested
opposite edge still supported in the exterior. We will even
allow any valid additive credits on the surviving packet at the
prescribed drop one. We do not compare with unrestricted
exchange or with changing the opening.

First, a graph without triangles or five-cycles and with
independence number at most $t$ has order at most
$2t\sqrt t+t(\sqrt t+1)$. In any induced remainder the first
and second distance layers of a vertex are each independent.
An edge in the second layer would give a triangle or a five-cycle.
While a vertex has degree at least $\sqrt t$, take its neighbours
and discard both layers and the centre. This discards at most
$2t+1$ points per step, and at most $\sqrt t$ steps occur since
the sets taken are jointly independent. More precisely the
**closed neighbourhood plus layer two** has size at most $2t$:
the centre can join the second layer. The rest has maximum degree
below $\sqrt t$ and order at most $t(\sqrt t+1)$ by greedy
colouring. Since $M(t)=\Theta(t^2/\log t)$, a triangle-free graph
on $M(t)-t$ sites of independence at most $t$ must therefore
have a five-cycle for all sufficiently large $t$. Fix a constant
$B$ bounding the ratio of sites to tickets for all full templates
without five-cycles, including isolated requests.

Take $l\ge5$ labels $I$, together with an independent seed $x$
anticomplete to them. Write $J=I+x$. Use the following pieces.

* For each $i\in J$ use $q+1$ private edges $zw$ where $z$ sees
  all labels of $J$ except $i$ and $w$ sees $i$. These edges
  and contacts are bare.
* For each five-subset of $I$ make $W=10(q+1)l^2$ disjoint
  triangles, each with a designated edge. Its two ends see
  exactly the five labels of that subset outside the triangle.
  There are no further contacts there. In particular the third
  point is always an exterior tip.
* Give $x$ another $K(q+1)l$ private length-two paths starting
  at $x$, for a fixed integer $K>10(B+1)$. Add a disjoint
  triangle-free extremizer of cap $c$.

These graphs are four-clique-free. Put $b=W\binom l5$ and
$P=K(q+1)l$. Each triangle contributes two points with any label
choice by avoiding one designated endpoint. Each extra path
contributes one point with any choice. With exactly one label
of $J$ selected the private edges give one each. With $j\ge2$
selected precisely $(q+1)j$ private edges lose both options.
Consequently
$$
 C=c+2b+P+(q+1)(l+1)+1,\qquad
 \delta(U)=q|U|+1\quad (U\subseteq J,\ |U|\ge2)
$$
and every singleton label in $J$ has zero deficit. In particular
$x$ is an optimizing singleton for $q|U|-\delta(U)$.

Remove $x$, all its bare neighbours, and the $q+1$ remaining
points $z$ indexed by $x$. This costs
$k=1+P+(q+1)(l+2)$. Every safe selection in the induced remainder
can take $x$, giving (1) at $d=1$. The bare contacts of surviving
labels are private points $w$, and all other contacts induce the
designated matching with five users per edge. There are at most
$l^5$ different user sets. Thus (2) with a sufficiently large
fixed $A$ gives negative loss for large $l$.

In contrast, under the full-template test any common deletion
of fewer than $W$ exterior points leaves at least one intact
triangle for **every** five-subset. A five-cycle of sites is
impossible. Choose one requested name per cycle vertex, extending
the at most five names to a five-subset of $I$. All five sites
must hit the same designated edge. Disjointness at adjacent sites
would two-colour the cycle. Hence the site count is at most
$B$ times the ticket count. Even allowing arbitrary nonnegative
credits justified through $x$ on a subset of $I$, the total
ticket count is at most $(q+1)(l+1)$ by the deficit formula.
With $W$ or more deletions, even all full templates together
give at most $(l+2)(q+1)(l+1)$ sites by $M(t)\le t(t+1)$.
Thus in either case net loss exceeds $P/2$ for large $l$.
The small-template conclusion also allows omitting entire
groups. It is essential here that credits are justified by
the original seed deficits, and that the exterior and its
witnesses are taken after induced deletions.

To check the **exact** jump, take a large $N$ and choose
$N\le C\le2N$ with $\Delta_1(C)=O(N/\log N)$ by telescoping
as in [PacketBlocks §5](PacketBlocks.md). Put
$l=\lfloor(\log N)^{1/10}\rfloor$,
$q=\lfloor N/l^8\rfloor$ and choose $c$ by the cap equation.
Then $C-c=O(N/l)=o(N)$, $P=\Theta(N/l^7)\gg\Delta_1(C)$.
For the order ratio choose $C$ simultaneously with
$\Delta_{C-c}(C)=o(M(C))$, by taking both jumps within four
times their respective means. The difference $C-c$ is fixed
by $N$ before choosing $C$. The nonpadding order is $O(C-c)$,
so the order approaches $M(C)$ strictly from below by Ramsey
growth and superadditivity.

This example uses very large credits to separate the exact
prices. It does not assert the sampling scales of PacketOwners.
It also admits other easy openings and makes no claim about
first-failure minimality. The existence problem left by §3 is
to obtain sufficiently rare **incompatible** requests or to
handle high participation in a shared component. The theorem
does not solve that problem.

[Checks](sparse_activations.py) test simultaneous colouring,
projection, the cycle obstruction and the finite cost estimates.
