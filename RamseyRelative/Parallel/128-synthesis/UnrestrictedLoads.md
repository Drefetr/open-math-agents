# Shared omissions with unrestricted contact loads

The first concentration alternative of [SharedTips](SharedTips.md)
can be removed. Even if a single source point is used by many
requests, we may price all those requests and only then discard
the point once. Two different load thresholds suffice. Missing
blockers have a separate simultaneous insertion using the same
recipient label twice.

The conclusion holds on the **full source sets**, uniformly over
blocker choices. The remaining density alternative counts only
edges supporting actual crossing conflicts and survives one
common deletion anywhere, including in the recipient.

## 1. The statement at Ramsey order

Use a four-clique-free graph of safe rank $C$ at a least failing
cap, of order $n>M(C)$ where $M$ is the triangle-free Ramsey
order. Keep all bare edges and triangles frozen in this graph.
Fix any maximum $R$. For $0<\epsilon<1/2$ take
$\lambda=\epsilon/40$ and $k=\lfloor C^\lambda\rfloor$.
Take successive intrinsic maxima $T_1,\ldots,T_k$ outside $R$
and all earlier choices. They are disjoint originally safe sets.
For $Y\subseteq T_i$ let $c(Y)$ be the minimum omissions on $R$
admitting $Y$ safely. Write
$$
 d_i=C-|T_i|,\qquad h_i=\max_{Y\subseteq T_i}(c(Y)-|Y|-d_i)_+,
 \qquad D=\sum_i(d_i+h_i).
$$

A crossing conflict is a forbidden clique inside the union of
these sets and $R$ meeting at least two distinct source sets.
For any $Q$ in that union draw the cross edges (ends in different
sources) of all crossing conflicts disjoint from $Q$. Write $E_Q$
for the number of distinct edges drawn. A triangle using two
sources and $R$ contributes only its source edge. Triangles of
three source points contribute all their cross edges.

If all $h_i\le C^{1-\epsilon}$, one of the following holds.

* **Robust density.** For every $|Q|\le C^{1-30\lambda}$,
  $E_Q>C^{1+3\lambda}$.
* **Simultaneous requests.** For all but $O(C^{1-\lambda})$
  points $r\in R$, one can exclude at most **five** source indices
  depending on $r$. Every remaining source has a blocker of $r$,
  all such blockers are pairs, and every subcollection and every
  choice of one blocker in each passes the transversal test below.

More precisely, for **each** permitted $Q$ violating robust density,
the simultaneous tests hold even after removing from their lists
all triples meeting $Q$. The exceptional points and indices can
depend on $Q$. The original blockers and forced sets are fixed
before this removal.

In the second case each such $r$ is a tip of diamonds with at
least $k-6$ distinct other tips in $R$. For any fixed choice
of requests all but at most $\sqrt{k}$ of the remaining sources
participate with $\Omega(\log C)$ distinct additional tips each.
Thus even a concentration of all the contacts onto a small part
of each bank is covered by the same alternative.

In the first case after any permitted $Q$, the drawn graph has
a nonempty subgraph of
minimum degree at least $C^{2\lambda}$ by peeling, since it has
at most $kC$ vertices. The tips supporting its edges need not be
inside that subgraph.

## 2. The finite insertion rule

No Ramsey assumption is needed until §5. Fix $Q$ and abbreviate
$E=E_Q$, $D_0=D+|Q|$. Write
$$
                       L(s,w)=s+w\sqrt{2sE}.
$$
A blocker of $r$ is a bare neighbour singleton or a pair making
a triangle with $r$. For a test at $r$ use any index set $I$ of
size at least two and one blocker $B_i\subseteq T_i$ per index.
Let $F$ consist of points of $R$ with a blocker contained in
some $B_i$. List every triangle $xyz$ with
$x\in B_i,y\in B_j,i\ne j,z\in R-F$. The test passes if the
minimum number of points hitting the list, including both
requests and tips as options, is at least $|I|-1$.
Define the list **before** any deletion. In §4 call a test failed
when the sublist disjoint from the fixed $Q$ has transversal
number less than $|I|-1$. This includes every failure of the
original test.

Consider a family with a single test for each of some distinct
$r$. Permit an additional common deletion $P$ of request points.
Suppose the list remaining after $P\cup Q$ can be hit by at most
$|I|-2$ points for each test. If each surviving request point
is used by at most $w$ tests, then the family has size at most
$$
                          L(D_0+|P|,w).                           \tag{1}
$$

Indeed join two tests when surviving requests across them share
a drawn edge. This gives at most $w^2 E$ edges. For an independent
family take $Y_i$ to be the union of its **original** requests
in source $i$. Choose actual minimum omission sets $O_i$ on $R$
admitting the $Y_i$. Every tested point $r$ is compulsory in
each of its indicated omissions, so
$$
 |\bigcup O_i|\le \sum_i |Y_i|+D-\sum_r(|I_r|-1).
$$
Only the distinct principal labels are credited. Keep the
remaining recipient and the $Y_i$, then remove $P,Q$ and the
individual hitting sets. The size is at least $C-D_0-|P|$ plus
the number of tests in the independent family.

All conflicts in one source together with the recipient have
already been hit. In any remaining crossing conflict the source
points are connected by drawn edges, so all belong to one test.
They see its principal point, excluding bare cross edges and
triangles on three request points. Any further triangle with
a recipient tip was paid for by the forced set or the transversal.
This proves safety even if requests coincide within a source.
The cap bounds independence by $s=D_0+|P|$, so the random-order
bound gives $N^2\le s(N+2w^2 E)$ for $N$ tests. This proves (1).
In particular a point removed at the end can still force a real
omission in the comparisons. Charging it separately per use
would lose this conclusion.

## 3. Missing blockers in three sources

Clean $R$ separately against each $T_i$, removing a set $Z_i$
of size at most $4(d_i+h_i)$ as in [SharedTips §3](SharedTips.md).
Indeed two disjoint remaining blockers on the recipient of one
source point cost two omissions, so reserving those points at
each step gives at most $d_i+h_i$ steps. On $R-Z_i$ every
nonempty list of blockers of a source point has a common point.
Choose one such name for each nonempty list.

Let $F_i$ now denote points of $R-Z_i$ with no blocker on $T_i$.
For each edge on $F_i$ with a tip in $T_i$, fix one such tip
and direct the edge from the chosen name of that tip. This is
possible because the edge itself is a blocker there. With integer
$A\ge1$, greedily assign each point $r$ one outgoing edge $r z$
if available, allowing each leaf $z$ at most $A$ uses. At most
$C/A$ leaves saturate. Unassigned, unsaturated points span no
edge of this graph, so they can all join $T_i$ together and
number at most $d_i$. Each assignment supplies its actual tip
$x_i(r)\in T_i$. Different names use different tips.

Except for at most $5D+kC/A$ recipient points summed over
sources, every missing blocker has such an assignment.
For each $r$ with assignments in three or more sources, choose
two nonadjacent tips. This is possible because both are to be
chosen in the triangle-free $N(r)$. Make one request at $r$
for those two points. Join requests across drawn edges on the
surviving tips, at most $E$ edges by injectivity. Also join two
requests if their assigned recipient edges intersect in any
common source. Each request sees at most $4A$ others by this
rule, since a point is a name at most once and a leaf at most
$A$ times per source.

In an independent family, take the requested tips as $Y_i$.
Start with a minimum omission $O_i$ for this whole set. Add
$Z_i$ to the omissions. On the disjoint assigned edges replace
all omissions by just their names, at no additional cost since
each edge had to be hit. This is safe. Every conflict with one
source point uses its name or meets $Z_i$. Any restored leaf
belongs to $F_i$, so it cannot form a triangle with **two**
source points or be a bare neighbour of one. This is why the
leaves were chosen inside the free set, even though other
recipient edges could have supplied distinct tips.

The revised omissions now share the requested names, costing
at most $D+\sum_i|Z_i|$ above the total request size before
sharing. Combine as in §2 and delete $Q$. The two points in
each request are nonadjacent, so no further transversal is needed.
Independence is at most $s=5D+|Q|$. For $N$ requests,
$N^2\le s((1+4A)N+2E)$. Thus the number missing blockers in
more than two sources is at most
$$
           5D+kC/A+(1+4A)s+\sqrt{2sE}.                           \tag{2}
$$

## 4. Four rounds for arbitrary true blockers

Let $1\le A<B$ be integers. Consider recipient points for which
no deletion of at most three source indices hits every failed
test using true blockers. The following bound is simultaneous
over **all** choices, with no factor counting lists of blockers.
Put $P_A=8kC/A$ and $P_B=8kC/B$. The number of these points is
at most
$$
          4L(D_0,B)+D_0+P_A+L(D_0+P_B,4A).                     \tag{3}
$$

Start each point with no forbidden indices. In each of four rounds
choose one failed test per remaining point avoiding its previously
forbidden indices. This is possible by definition. Count loads of
request vertices in the current round before any deletion. Tests
using only vertices of load at most $B$ number at most $L(D_0,B)$
by (1). Set these points aside. For each other point flag one of
its requested blockers containing a vertex of load greater than
$B$, and forbid that source index for this point in subsequent
rounds.

Let $S_A,S_B$ be the unions over rounds of vertices exceeding
the indicated load in any round. There are at most $2kC$
incidences per round, so $|S_A|\le P_A$, $|S_B|\le P_B$.
Every surviving point has four flags in **distinct** sources.

* If at least two flags are contained in $S_A$, use those two
  original blockers and delete $S_A$ at the end. There are no
  surviving requests. Equation (1) with load zero bounds these
  points by $D_0+P_A$.
* Otherwise at least three flags have an endpoint outside $S_A$.
  Each is a pair, with one end in $S_B$ and exactly one outside
  $S_A$. The three outside ends all see the principal point, so
  two are nonadjacent. Use those two original flags and delete
  $S_B$ at the end. The two remaining ends need no transversal.
  Each such end had load at most $A$ in each of four rounds, so
  (1) gives $L(D_0+P_B,4A)$.

This proves (3). The last two tests need only pass the insertion
rule after their common deletion. They need not have failed the
original transversal test by themselves.

## 5. Putting the estimates together

At a least failure the [smaller-cap comparison](RankLoss.md)
gives $d_i=O(\sqrt{kC\log C})$ since at most $kC$ points were
deleted before each source was taken. Under the price hypothesis
$D=O(C^{1-30\lambda})$. Indeed $kh_i\le C^{1-39\lambda}$ and
$k\sqrt{kC\log C}=O(C^{1/2+3\lambda/2}\sqrt{\log C})$ with
$\lambda<1/80$.

If robust density fails, fix one witnessing $Q$, so
$D_0,s=O(C^{1-30\lambda})$ and $E\le C^{1+3\lambda}$.
Take $A=\lceil C^{2\lambda}\rceil$, $B=\lceil C^{10\lambda}\rceil$.
Then (2) is $O(C^{1-\lambda})$. In (3) we have
$P_A=O(C^{1-\lambda})$, $P_B=O(C^{1-9\lambda})$ and
$$
 B\sqrt{D_0 E}=O(C^{1-7\lambda/2}),\qquad
 A\sqrt{(D_0+P_B)E}=O(C^{1-\lambda}).
$$
Thus (3) has the same required bound. Outside the two exceptional
sets exclude the at most two missing sources and the at most
three hitting indices. The conclusions about tips follow from
[SharedTips §2](SharedTips.md), since two retained indices with
even one bare request would have an empty list. This proves §1.

[Checks](unrestricted_loads.py) exercise the free-leaf replacement,
shared insertions and the two load cuts. The argument leaves open
whether robust density or the simultaneous diamond configuration
can always be converted to a payment or an order gain. It is a
paper result and uses no new Ramsey threshold.
