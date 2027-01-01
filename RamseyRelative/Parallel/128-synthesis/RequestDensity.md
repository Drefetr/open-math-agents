# Paying only for contacts tested by the site graph

The separation bill in [PacketBlocks](PacketBlocks.md) can charge
two different kinds of collision on **every** pair within a group.
We can instead pay for internal conflicts on individual requests
and common neighbours only along a sparse graph chosen *after*
seeing the prices. Even a small fixed density of affordable edges
in every substantial subfamily suffices. The test permits arbitrary
links. It uses the actual cleared graph throughout.

## 1. Physical charges

Use a four-clique-free graph $H$ of order $n-k$, independent labels
$I$ of size $l$, and integers $q\ge0$, $1\le d\le C$ with
$$
 |S|+q|S\cap I|\le C-d
 \quad\text{for every safe set in }H.                         \tag{1}
$$
Safety excludes triangles and bare edges. For a nonempty request
$T\subseteq I$ put $R_T=N_H(T)$, the union of its open neighbourhoods.
Make the following list of sets in $R_T$.

* Include every triangle and every edge bare in $H$.
* Include every edge incident to a point joined by a bare edge
  to some member of $T$.

Write $c(T)$ for its minimum transversal size. For a pair of
requests put $p(T,U)=|R_T\cap R_U|$. Use a triangle-free site graph
$Q$ labelled by requests, with every independent set of sites
requesting at least its size in distinct names. Take one common
exterior deletion $Z$ hitting all site lists and containing all
intersections on site edges. In particular we can take
$$
 |Z|\le\sum_s c(T_s)+\sum_{st\in E(Q)}p(T_s,T_t).              \tag{2}
$$
Repeated physical points cost only once, even across these two sums.

Remove $I\cup Z$, install $q+1$ disjoint copies of $Q$, attaching
each site to $R_{T_s}-Z$. Every site edge is bare. Each row is
triangle-free, no bare exterior edge of $H$ acquires a tip, and
a bare neighbour of a requested name still has a bare contact to
the site. Indeed it is isolated in the row and adjacent rows are
disjoint. This also excludes four-cliques. The exterior part of
a safe selection can take all names requested by its selected
sites in $H$. A triangle through one such name would give a
triangle through its site, and two names are independent.
Selected sites in each copy are independent, so (1) gives cap
at most $C-d$. The loss is
$$
 K=k+l+|Z|-(q+1)|Q|.                                         \tag{3}
$$
At $n>M(C)$ this contradicts smaller-cap comparison if
$K<\Delta_d(C)=M(C)-M(C-d)$, where $M(j)$ is maximum triangle-free
order at independence at most $j$.

## 2. A density test for funding

Fix an integer $A\ge2$. Put $N=2Al$, $h=\lfloor l/2\rfloor$.
Call a pair eligible if its requests are disjoint and $p\le w$.
Suppose a list of $N$ positions with $c\le w$ satisfies

1. every sublist of at most $h$ positions requests at least
   its size in distinct names,
2. every $h$ positions span at least $\lambda N^2$ eligible pairs,
   for fixed $\lambda>0$.

For $D=4/\lambda$, assume
$$
 w\le (q+1)/(8(1+4D)).
$$
For sufficiently large $l$ we have
$$
                      K\le k+l-(q+1)Al.                       \tag{4}
$$

Indeed sample eligible edges independently at rate $D/N$.
The probability of an independent $h$-set is at most
$2^N\exp(-D\lambda N)$. Expected edge and triangle counts are
at most $DN/2$ and $D^3/6$. Thus one sample has no such set,
at most $4DN$ edges and fewer than $N/4$ triangles. Remove a site
per triangle. The first list condition now applies to every
independent set. Equation (2) costs at most $(q+1)N/8$, proving (4).

### Passing from a distribution to a list

Write $\eta=1/(5A)$, $\rho=\eta/8$. Let $\mu$ be any probability
law on requests with $c\le w$ satisfying
$$
 \mu(T\subseteq B)\le 2(|B|/l)^r\quad (|B|\le h),\qquad
 r=\lceil\log_2(256 e^2 A)\rceil+2.                           \tag{5}
$$
Suppose in **every** subfamily of mass at least $\rho$, two
independent draws conditioned to belong to that family are
eligible with probability at least a fixed $\delta>0$.
Then the list exists with
$$
 \sigma=\rho\delta,\quad L=\lceil1/\sigma\rceil,\qquad
 \lambda=\eta^2/(32L).
$$

Sample $N$ positions independently. A failure of the first condition
on $s$ positions traps their union in some $s$ names. By (5) the
union bound over positions and names is at most
$\sum_{s=1}^h[4e^2 A(s/l)^{r-2}]^s<1/32$.

For any choice of at most $L$ sample indices, remove the eligible
neighbours of their requests from the **population**. In the
remaining population $R$ put
$$
 U=\{T\in R:\mu(R\cap N_{\rm elig}(T))<\sigma\}.
$$
Then $\mu(U)<\rho$, since otherwise the joint eligible mass on
$U$ would be both below $\sigma\mu(U)$ and at least
$\delta\mu(U)^2$. Conditional on those indices' values the other
draws are still independent. The probability of at least $\eta N/2$
sample positions in $U$ is at most
$\exp(L+(e-1)\rho N-\eta N/2)$ by the exponential moment.
With high probability no choice among the $O(N^L)$ lists does this.

If some $h$ positions span fewer than $\lambda N^2$ eligible edges,
discard those of degree above $\eta N/(4L)$ in this sublist.
This costs at most $\eta N/4$ positions by degree sum. Starting
with the whole population, whenever a remaining position lies
outside $U$, record its index and remove all its eligible neighbours
from both population and remaining positions. Recompute $U$.
Each step removes mass at least $\sigma$ and at most $\eta N/(4L)$
positions. Hence at most $L$ steps leave at least $\eta N/2$
positions in the final $U$, since $h\ge\eta N$ for large $l$.
This contradicts the simultaneous sample bound. Positions may
repeat a request and the eligibility graph has no loops.

In particular assume $k\le(A-2)(q+1)l$ in a first failure.
For any fixed $\delta>0$ take $w$ equal to the displayed ceiling
in §2. Either more than half the requests from $r$ independent
uniform name draws have $c>w$, or condition on the cheap requests.
This law satisfies (5), so some subfamily of conditional mass
at least $\rho$ has eligible probability below $\delta$.
There the chance of sharing a name is at most
$4r^2/(\rho^2 l)$ by undoing both conditionings. Thus with
probability at least $1-\delta-O_A(1/l)$ the requests are disjoint
and have **more than $w$ actual common exterior points**.
The threshold depends on $\delta$. The conclusion does not
give a common set of points across different pairs.

## 3. Separation on one actual opening

Here every label pair has both common bare neighbours and a
length-three path. Even with a common deletion, fully separated
groups lose. The list test in §2 wins. This tests the deterministic
list hypothesis, without requiring the population hypothesis.

**A fixed pattern.** Take $A=64$. For some sufficiently large even
constant $b$ use $2Ab$ positions requesting subsets of $b$ names,
with a graph $Q_0$ on positions. We require small-set Hall up to
$b/2$, independence below $b/8$, and disjoint requests on edges.
The graph $P$ joining names requested across edges must be
triangle-free.

To see existence start with $4Ab$ positions with independent
uniform draws as in (5) using $2A$ in place of $A$. Small-set Hall
fails with probability below $1/32$. Independently sample position
edges at rate $D'/b$ with $D'$ a sufficiently large constant.
An independent set of size $\lceil b/8\rceil$ is absent with high
probability by the union bound over at most $2^{4Ab}$ sets.
In the graph of positions, names, incidence edges and sampled edges,
the expected number of simple cycles of lengths 3 through 9 is
bounded independently of $b$. For a specified cycle of length
$j$ its probability is $O(b^{-j})$, since each position requiring
$s$ specified incidences pays at most $(r/b)^s$ with the adjusted
$r$. Remove one position per short cycle and trim to $2Ab$ positions.
A shared name across an edge gives a triangle before trimming,
and a triangle of $P$ gives an odd closed walk of length nine,
hence a short odd cycle. Both are excluded.

Replace each name by $m$ labels and each position by $m$ copies
requesting all fibres of its names. Now $l=bm$. A sublist of
size at most $l/2$ using $j$ distinct positions requests at least
$m\min(j,b/2)$ labels. Every $l/2$ positions in the lift use
at least $b/4$ original positions at multiplicity at least
$m/(8A)$, since smaller multiplicities total at most $bm/4$.
Two such original positions are adjacent. If all lifted edges
are eligible this gives §2 with $\lambda=1/(256 A^4 b^2)$.

**Graph.** Take independent labels $J=I\cup\{x\}$ with the $l$
labels of the lift in $I$. For each label in $J$ use $q+1$ private
edges $zw$ with $w$ seeing that label and $z$ seeing all other
labels. Add $30(q+1)l$ private length-two paths starting at $x$.
For each unordered pair in $I$ add

* one common neighbour if its names are adjacent in $P$,
  and $20(q+1)$ common neighbours otherwise,
* a separate length-three path joining the pair.

Give each of these common neighbours and both interiors of each
pair path a separate pendant leaf. Let $a$ count these leaves.
Add a disjoint triangle-free extremizer of cap $c_0$. All auxiliary
vertices are fresh and there are no further edges. The graph is
triangle-free, with
$$
 C=c_0+a+30(q+1)l+(q+1)(l+1)+1.
$$
Indeed the leaves and far ends always attain their respective
bounds. A singleton label permits one point per private edge.
With $s\ge2$ labels exactly $(q+1)s$ private edges lose both
options, giving deficit $qs+1$.

Open $x$, deleting it, its neighbours and all remaining private
$z$ points. Now $k=1+30(q+1)l+(q+1)(l+2)$, with (1) at $d=1$
since every surviving independent selection can take $x$.
Only the pair paths can contribute internal edges to a row.
Across lifted edges only the cheap common neighbours contribute.
Thus $c,p\le l^2$ on the tested sites and edges respectively.
For $q/l^2\to\infty$ equation (4) gives negative loss.

**Comparison.** Keep this opening and the PacketBlocks rule,
even permitting additional deletions and arbitrary additive
credits allowed by the original seed condition. The sum of
positive excesses over $q$ is at most $q+1$ by taking $x$ with
all labels of positive excess. Call a pair expensive if its names
are nonadjacent, including equal names. Each group of size $j\ge4$
contains at least $j^2/8$ expensive pairs by the triangle-free
edge bound on the blow-up of $P$. It installs at most $2j^2$
sites by the elementary Ramsey recursion $M(j)\le M(j-1)+j+1$
(split at a vertex). Charge at most 16 sites per expensive pair
occurrence. With ordinary tickets each distinct expensive pair
occurs at most $q+1$ times and costs $20(q+1)$ distinct deletions
to separate. Occurrences using excess tickets total at most
$(q+1)l$. Groups of size at most three install at most four sites
per ticket by the same recursion. Hence even ignoring the cost
of removing labels, net loss is at least
$$
 k-16(q+1)l-4(q+1)(l+1).
$$

For clarity these graphs can approach Ramsey order in ratio.
Take a large scale $B$, $l$ a multiple of $b$ asymptotic to
$(\log B)^{1/3}$, $q=\lfloor B/l^3\rfloor$. The offset
$f=C-c_0=O(B/l)$ is fixed before choosing $C$ in $[B,2B]$.
By averaging telescoping differences and the standard
$M(t)=\Theta(t^2/\log t)$ estimate used in
[PacketBlocks](PacketBlocks.md), choose $C$ simultaneously with
$\Delta_1(C)=O(B/\log B)$ and $\Delta_f(C)=O(f B/\log B)$
(take four times each average). Thus the preceding loss exceeds
$\Delta_1(C)$, while $M(c_0)/M(C)\to1$. The input order is
strictly below $M(C)$ since the improved output is triangle-free
at smaller cap and larger order.

This comparison concerns a fixed opening only. In particular
the example has unusually large credits and admits direct
deletions at other depths. The missing universal step is finding
a funded opening when cheap requests are scarce or a positive-mass
family has concentrated pairwise incompatibility. No first failure
is constructed. [Checks](request_density.py) test the physical
charges, lifting and sampling argument on finite controls.
