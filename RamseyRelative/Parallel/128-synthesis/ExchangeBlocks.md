# Exchange blocks, repeated triggers and a half-size obstruction

A small one-sided payment need not give a near-perfect matching of
single exchanges. We construct disjoint safe banks with an actual
maximum recipient, **zero** positive net payment and source deficit
$o(C)$, where even unrestricted single replacements match at most
$(1/2+o(1))C$ positions. Independent two-point switches recover
$C-o(C)$ positions in the same graphs.

We give a sufficient test for a proposed partition into exchange
blocks. It uses the payment on the original banks once. It also
gives actual simultaneous defences against groups of outsiders
across an entire product of choices.

## 1. Counting distinct triggers

Work in one four-clique-free graph of safe rank $C$. Freeze the original
bare edges and triangles as conflicts. Take a maximum $R$ and a disjoint
safe $T$ of size $C-d$. Let
$$
 h=\max_{Y\subseteq T}(p(Y)-|Y|-d)_+,\qquad
 p(Y)=C-\max\{|A|: A\subseteq R,\ A\cup Y\text{ safe}\}.
$$
As in [UniversalCompletions §1](UniversalCompletions.md), remove
$Z$ from $R$ by reserving two disjoint remaining blockers per step
of a given owner in $T$, until impossible. Then $|Z|\le4(h+d)$.
On $R'=R-Z$ choose any common point $c_t$ of the blockers of $t$
whenever these exist. A blocker is a bare singleton or the two
other points of a triangle.

Partition $T$ arbitrarily into nonempty blocks. Give a block $B$
capacity $|B|$. Join a nonfree $r\in R'$ to each block hitting
every blocker of $r$ on $T$. Join a free $r$ to each block
containing a $t$ with $c_t=r$. These are its triggers. Each
incidence uses a real adjacency to the block. Put
$$
 E=\sum_{r\in R'}(\deg_{\rm triggers}(r)-1)_+,\qquad f=h+|Z|+d.
$$
A nonfree point has at most two triggers, while a free point can
have many. Match points injectively to block slots. The number $l$
of vacant slots in a maximum matching satisfies
$$
 \boxed{l\le f/p+4Cp+(1-p)E\qquad(0<p\le1).}                    \tag{1}
$$
In particular $l\le E+4\sqrt{Cf}$, taking a limit at zero and
using the trivial bound if $f>4C$.

For any collection of blocks of total size $w$ with neighbour set
$N$, sample each block independently with probability $p$ and let
$D$ be their union. Complete $T-D$ with a largest compatible
$A\subseteq R$. Thus $|A|\ge |D|-h$. Free points in $A-Z$ with no
sampled trigger can all accompany the full $T$. A triangle using
two of them would have a tip in $D$ and use that tip's common
point. Hence at most $d$ such points occur.

For each nonfree point fix a blocker on $T$. For each block meeting
it that is not a trigger, fix a further blocker missing that block.
An entrant with no sampled trigger requires one sampled block
meeting the first blocker and a different sampled block meeting
its corresponding further blocker. There are at most four specified
pairs per point. This costs at most $4Cp^2$ in expectation.

A point with $a>0$ triggers in the collection is reached with
probability $1-(1-p)^a\le p+(a-1)p(1-p)$, by charging later hits
only if the first trigger was missed. Consequently
$$
                  pw\le f+p|N|+p(1-p)E+4Cp^2 .
$$
Hall's deficiency formula on identical copies of each block gives
(1), since a maximizing subset of slots may take whole blocks.
In particular replacing the reach probability by $p$ alone would
lose the repeated-trigger term. For singleton blocks each matched
pair gives an actual safe single exchange on $T$.

## 2. From a matching to simultaneous choices

Let the largest block size be $b$. Discard incompletely filled
blocks, losing at most $bl$ positions. A remaining block has two
states, its original points or its assigned entrants. Draw an arc
$B\to F$ between distinct retained blocks if some $t\in B$ names
an entrant assigned to $F$. Whenever $F$ is switched require $B$
switched too. Every such row is safe. A conflict with one entrant
lost a point of its trigger block or was impossible by freedom.
For a conflict with two entrants its retained tip must name one
of them, excluded by the rule. Omitting entire blocks in either
state only relaxes the test on surviving blocks.

If $u$ blocks have more than one distinct outgoing neighbour, set
them aside too. This leaves a functional digraph with outdegree
at most one. For singletons $u=0$. Between its all-original and
all-switched rows there is a path changing one point at a time
with at most $2b$ further points missing. Process indegree-zero
blocks first, removing their originals and adding their entrants.
When only cycles remain empty one block of a cycle, process the
others in arc order, then fill the empty block. During each change
the partial states are subsets of safe states with the vacant
block omitted.

For any integer $H\ge1$ we can instead retain blocks covering at
least $C-s_0$ positions with
$$
                 s_0=d+b(l+u)+2bC/(H+1) .                         \tag{2}
$$
They split into components of at most $H$ blocks with **all**
choices of component states safe. Indeed break every cycle in
a component larger than $H$ by deleting one block, costing at most
$C/(H+1)$ blocks. In each resulting large tree delete a deepest
vertex whose current subtree exceeds $H$ vertices, setting its
child subtrees aside. Each deletion accounts for at least $H+1$
vertices, proving the other half of the bound. This uses the
separator idea of [SwitchEntropy](SwitchEntropy.md) with both
orientations of mixed triangles and bare edges allowed.

## 3. A common exterior for every setting

Let the actual deficit after (2) be $s$. Use outsiders disjoint
from the two banks. A group $X$ profits on row $F$ if
$s_G(F\cup X)>|F|$, with rank measured using frozen conflicts.
Suppose a group can force profit by specifying at most $k$
component bits, whatever happens on the remaining components.
This includes any profitable group with contacts in at most $k$
components, since only neighbours can matter.

Exclude at most
$$
                         q(C+1)2^k s                              \tag{3}
$$
outsiders. On the remainder **no** group of size at most $q$
can force such a profit. Indeed take a maximal disjoint mutually
anticomplete list of such groups. A uniform independent choice of
component bits gives expected profits on at least a $2^{-k}$
fraction of the list. On any realized row all profitable groups
can make their returns simultaneously, counting dropped row
contacts only once as in [UniversalCompletions](UniversalCompletions.md).
So at most $s$ profit. Exclude the closed neighbourhoods of the
list, using the degree bound $C$.

For example at least-failure order, if $s=O(C^{1-\epsilon})$ and
$q2^k\log C=o(C^\epsilon)$, (3) costs $o(n)$ by
[Ramsey growth](RankLoss.md). One can pack [physical records](RecordSplits.md)
afresh there. This gives one actual row per setting defending
all sublists using at most $q$ users and touching at most $k$
components, including returns that mix the records. Larger contact
sets are covered when the profitable setting has a short sufficient
specification. The assumptions on $s$ and the specification are
material. For bounded $b$ a power saving in $h+d+E+u$ suffices
for a power saving in (2) by taking $H$ a suitable power of $C$.

## 4. Why single exchanges can miss half the bank

Take a triangle-free graph $F$ on $a$ points with
$\alpha(F)=o(a)$ along a growing family, available by
[Ramsey growth](RankLoss.md). On $m=a^2$ indices in a square
grid let $P$ consist of copies of $F$ within rows and $Q$ of
copies within columns. They are edge-disjoint and triangle-free,
with independence numbers $a\alpha(F)=o(m)$.

At each index $i$ take four points $t_i,u_i,r_i,z_i$. Install
the two triangles on $t_i u_i$ tipped by $r_i,z_i$. For each
$ij\in P$ join $t_i,t_j$ and tip this edge by **both** $z_i,z_j$.
For $Q$ do the same with the $u$ points. No further edges occur.

All edges are marked. The $r,z$ points together are independent.
The source side of all $t,u$ is triangle-free because the only
cross-layer edges form a matching. This proves four-clique-freeness.
Moreover $z_i$ sees just its own vertical edge and the two stars
at $t_i,u_i$ in that side. There are no further edges in its
link by triangle-freeness and edge-disjointness of $P,Q$.

Let $g$ maximize $|I|+|J|$ over disjoint index sets independent
in $P,Q$ respectively. Then $g=o(m)$ and the exact cap is
$$
                              C=2m+g.
$$
A safe set uses at most three points per index. Taking three
requires $r_i,z_i$ and exactly one source point. Indices taking
three via $t$ must be independent in $P$, and those via $u$
independent in $Q$. Conversely take all $r,z$ and those chosen
source points for maximizing $I,J$. This gives the required
maximum $R$. Use the remaining source points as $T$, so $d=2g$.

For any $Y\subseteq T$ first omit the $g$ extra source points
from $R$. At each index represented once in $Y$ omit $z_i$, and
at each represented twice omit both $r_i,z_i$. This costs
$g+|Y|$ and is safe by the link description. Thus **$h=0$**.

Every $r_i$ on an untouched index can replace either $t_i$ or
$u_i$, but only one of them in a matching. Almost every $z_i$
cannot replace any single point. Indeed in the remaining $t$
layer the isolated indices form an independent set of $P$,
and likewise for $u,Q$. Outside these exceptions and $I\cup J$,
$z_i$ has disjoint blockers $t_i t_j$ and $u_i u_k$ still in $T$.
Thus even a matching allowing nonadjacent single replacements
has size between $m-g$ and $m+g+\alpha(P)+\alpha(Q)+g$.
The limiting fraction is exactly one half. The example does not
assert a universal half lower bound.

In contrast, drop all indices in $I\cup J$. On the remainder
any combination of $\{t_i,u_i\}$ and $\{r_i,z_i\}$ is safe.
Every original triangle uses a vertical source pair or uses a
source point together with its own $z$ point. In fact one can
also keep the lone remaining source points of the exceptional
indices fixed. This last statement uses the absence of their
$z$ points. On each intact index the two triggers of the private $r_i$ become one block trigger. The same block also hits every blocker of $z_i$ on $T$.

**A smaller source deficit.** The grid is convenient for tests.
For the asymptotic construction only edge-disjoint triangle-free
$P,Q$ of small independence number were needed. Start on $m$
indices with one triangle-free graph of independence number
$A=O(\sqrt{m\log m})$ by the same Ramsey bound. Colour each edge
independently red or blue. Each $k$-set contains at least
$k(k/A-1)/2$ edges by the random-order independence bound.
Thus the probability that some $k$-set misses one colour is at
most $2m^k 2^{-k(k/A-1)/2}$. For
$k=\lceil 4A\log_2 m\rceil$ this tends to zero. Using the two
colour classes gives the same half-size obstruction with
$d=O(\sqrt C\log^{3/2} C)$ and $h=0$.

This is a below-order obstruction to inferring near-perfect single
exchanges from the payment and cap hypotheses. Its order $4m$
is only linear in $C$. It leaves open whether Ramsey order forces
a useful block partition in the general case, or whether profit
against the resulting rows can be converted to an order gain.
[Finite checks](exchange_blocks.py) test both arguments.
