# Forcing a mixed return or packing short contradictions

At a maximum pool the withdrawal in [ContactDeadlines](ContactDeadlines.md)
can put the same maximum back. Here both candidate returns have
a prescribed number of points from the pool, far from either
endpoint. A small common transversal of short certificates gives
one of these returns. The certificates are contradictions for
the **original** constraints, with no projection of a triangle
onto a stronger pair.

For example fix any maximum $T$ in a least failure and
$0<\epsilon<1/12$. Either there is a safe selection of deficit
at most $\epsilon C$ retaining between $C/3$ and $2C/3$ points
of $T$, or the following holds for large $C$.

* One can fix $\Omega_\epsilon(C/\log C)$ disjoint exterior
  selections of deficit at most $\epsilon C/2$.
* On **each** selection and for **every** bisection of $T$
  there are $\Omega_\epsilon(C/\log C)$ contradictions, each
  using $O_\epsilon(\log C)$ original forbidden cliques.
  Within that selection the supports are vertex-disjoint,
  including their points of $T$. Their total support size is
  $\Omega_\epsilon(C)$.
* The selections can be fixed before the splits. Even if the
  bisections are chosen separately, the packings share no
  exterior point or contact between $T$ and the exterior.
  A point of $T$ can recur in different selections.

## 1. Testing the two returns together

Work in a four-clique-free graph of safe cap $C$, freezing
the bare edges and triangles throughout. Fix a safe maximum
$T=A\sqcup B$ and any safe $S$ outside $T$, $|S|=C-d$.
Give each point of $S$ two literals for allocation to $A$ or
$B$. For every forbidden clique in $A\cup S$, prohibit assigning
all its exterior points to $A$. Do the same for $B$.

These are units or binary clauses. A unit comes from an original
bare contact or a triangle with two points on that shore. A binary
clause comes from a triangle with a single shore point. Keep the
actual source of every clause, even with repetitions. Cliques
crossing both shores play no role. A satisfying assignment is
exactly a pair of safe returns covering $T\cup S$ with the
specified intersections with $T$.

Use the ordinary implication digraph, writing $\bar u$ for the
opposite literal. Prohibiting $u,v$ together gives $u\to\bar v$
and $v\to\bar u$. Prohibiting $u$ gives $u\to\bar u$.
Every arc has its reversed complement. A certificate consists of
paths $u\leadsto\bar u$ and $\bar u\leadsto u$. Its support is
the union of the original cliques supplying the arcs. Each
certificate uses both shores since either shore's clauses alone
can be satisfied by assigning everything to the other shore.

Deleting a point of $T$ cancels all clauses using that source
point. Deleting a point of $S$ cancels every clause using its
variable. No new bare contacts are imposed. This rule is exact
for the return problem in the original graph.

## 2. A short-path deletion lemma

For an integer $r\ge1$ put $\rho=C^{1/r}-1$. If there is no
certificate with **each** path of length at most $2r$, then
one can satisfy the remaining formula after dropping at most
$$
                    \frac{\rho}{1+\rho}|S|                         \tag{1}
$$
variables. The lemma applies to any formula on at most $C$
variables with $|S|$ the current number. It requires no bound
on degrees or on the number of occurrences of a clause source.

Indeed choose a literal $u$ whose opposite is unreachable in
$2r$ steps. Such a direction exists on every remaining variable.
The forward ball $D_r$ contains no complementary pair, since
paths to a pair concatenate by reversed complementation into
a path to $\bar u$. Therefore $|D_r|\le C$. Some $0\le j<r$
has $|D_{j+1}|\le (1+\rho)|D_j|$ by multiplication from $|D_0|=1$.
Assign the literals of $D_j$ true and drop all frontier variables
in $D_{j+1}-D_j$. This costs at most $\rho$ times the number
assigned. A clause with a newly false literal either has its
other literal forced true or meets the frontier. A violated
unit would force a complementary pair. Consequently one can
remove the assigned variables and all incident clauses.
No new implication is required. Iterate on the induced formula.
Summing the cost relative to the assigned population gives (1).

## 3. Finite test, including the source bill

Suppose $Z\subseteq T\cup S$ meets the support of every such
short certificate. Put $z=|Z|$, $s=|S-Z|$, and
$w=\lfloor(1-C^{-1/r})s\rfloor$. There exists an originally
safe return $F$ with
$$
 \boxed{\quad C-|F|\le\lfloor(d+z+w)/2\rfloor,\qquad
          F\cap T\in\{A-Z,B-Z\}.\quad}                              \tag{2}
$$
Delete $Z$ in the formula. No short certificate survives,
so apply (1). The two safe outputs together have at least
$2C-d-z-w$ points. Take the larger. The retained part of $T$
is known exactly on each side, including when $Z$ uses sources.

In particular set an integer target $g$ and an allowed interval
$[a,b]$ for the overlap. Choose $p\ge0$ with
$$
 a+p\le\min(|A|,|B|),\qquad \max(|A|,|B|)\le b,\qquad
 d+p+(1-C^{-1/r})|S|<2g+2.                                        \tag{3}
$$
If no safe return in the interval has deficit at most $g$,
every support transversal has size greater than $p$. A maximal
disjoint packing of short supports therefore uses more than
$p$ vertices and contains more than $p/(12r)$ certificates.
Indeed its union is a transversal, and $4r$ arcs cost at most
$12r$ points including all tips. The same proof after an
adversarial deletion of $q\le p$ points leaves a packing with
total support greater than $p-q$, using the original split and
the surviving clauses. This applies even when $T$ is shared
by other experiments.

There is an exact interpretation without the length cutoff.
The minimum support transversal over all certificates equals
the minimum number of points to remove so both prescribed
returns can be made simultaneously. In one direction every
contradiction must be hit. In the other, after the transversal
there is no mutually reachable complementary pair, and the
ball argument with radius larger than the literal count has
a zero frontier. This exact cost controls the **sum** of the
two deficits. A large cost alone need not exclude a good
individual return.

## 4. Supplying the exterior from Ramsey order

Let $n>M(C)$ at the least failing cap, where $M$ is triangle-free
Ramsey order. After any preliminary exterior deletion $Y$, take
disjoint safe selections of size $C-d$ outside $T\cup Y$ until
no more are available. For $0\le d<C$ the number $l$ satisfies
$$
       l(C-d)\ \ge\ n-C-|Y|-M(C-d-1).                               \tag{4}
$$
The induced remainder has intrinsic rank at most $C-d-1$ since
intrinsic safety implies original safety. Apply smaller-cap
comparison. This argument does not require maximum order or a
tie-break on marked edges.

Take $g=\lfloor\epsilon C\rfloor$, $d=p=\lfloor g/2\rfloor$,
$r=\lceil 2\log(C)/\epsilon\rceil$, and bisect $T$ as evenly as
possible. Then $1-C^{-1/r}\le\epsilon/2$, so (3) holds for
the interval in the introduction for large $C$. Disjoint union
gives $n-M(C-d-1)>M(d+1)$. By [Ramsey growth](RankLoss.md)
this is at least a constant times $C^2/\log C$. Thus (4)
supplies the stated family even after any sufficiently small
constant times $C^2/\log C$ preliminary deletions. All
quantifiers now follow from (2)–(3). In particular the total
number of certificates with mutually disjoint exterior supports
is $\Omega_\epsilon(C^2/\log^2 C)$.

## 5. Joining pivots using distinct contradictions

Here is a way of using different splits together. Widen the
target overlap interval to $[C/5,4C/5]$, still with deficit
at most $\epsilon C$. If there is no such return, there is a
tree on **more than $3C/4$ pivots** of $T$. Each edge is
realized by a two-step path in $G$ through a point outside $T$.
Every edge has its own short contradiction from the preceding
test. The exterior supports of these contradictions are disjoint
even including all triangle points. Each pivot occurs in
$O_\epsilon(\log C)$ supports, counting also occurrences away
from the tree paths. The splits may vary between edges.

Keep $d,p,r$ from §4. Now (3) holds whenever both shores
have size at least $C/4$, since $p<C/20$. Every short
contradiction contains a two-step path across that split.
Indeed follow its closed implication walk. Consecutive
clauses prohibit opposite allocation values since the first
forces the literal from which the second continues. Their
source cliques therefore use opposite shores and share the
intermediate exterior variable. Choose one pivot from each
of those sources. Both are adjacent to that variable.

Start with isolated pivots. Until some tree is larger than
$3C/4$, split the trees intact into two such shores. Use a
single tree in $[C/4,3C/4]$ if possible, otherwise accumulate
small trees until first reaching $C/4$. Find a short
contradiction and add its indicated edge, joining two different
trees. The path is retained with its original sources even
when later splits put the two pivots together.

To check availability, forbid any pivot used in at least
$D=\lceil 36rC/p\rceil$ previous supports. At most $p/3$
pivots are forbidden since fewer than $C$ steps each used
at most $12r$ points. Choose an exterior selection with at
most $p/3$ of its points already spent. Such a selection
exists as soon as $l>36rC/p$, by the same count and
disjointness. This holds in §4 for large $C$. Forbid its
spent points too. The total forbidden bill is at most $p$,
so (3) supplies the required short contradiction avoiding
all of them. Charge its whole support. This proves the
degree and disjointness assertions. In fact disjoint batches
of $\lfloor36rC/p\rfloor+1$ selections give
$\Omega_\epsilon(C/\log^2 C)$ such trees with disjoint
exterior evidence across all trees.

The paths alone forget why the two pivot contacts were
selected. Keeping the certificates records their incompatible
allocation requirements. Different tree edges need not be
incompatible for a single final split.

## 6. A control and the remaining obstruction

Take a complete bipartite graph with shores $T,S$ of size $C$.
Every split of $T$ into two nonempty parts forces opposite units
at every point of $S$. A support transversal costs exactly
$\min(|A|,|B|,C)$, by removing a shore part or all exterior
points. A matching of that size of disjoint three-point supports
realizes the lower bound. Every safe set meeting $T$ stays in
$T$. Thus the obstruction can be genuine for one layer.
This graph has order $2C$ and fails the large-order hypothesis
for growing $C$.

The remaining question is whether all the layers can sustain
these contradictory systems at Ramsey order. A binary step
spends a triangle inside the union of the two selections,
whereas opposite units can already be paid by bare edges.
The present proof does not exclude either source across layers
and gives no unconditional order gain.

[Finite checks](mixed_returns.py) accompany the proof.
