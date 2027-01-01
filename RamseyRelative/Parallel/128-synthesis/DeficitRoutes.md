# Turning conditional deficits into an order gain at a shared cut

A conditional deficit can pay for new vertices **without clearing
the neighbourhood of the seed**. Use the seed and a label together
only when a site asking for them is selected. A common deletion
needs to separate their contact rows and can leave most contacts
in place. There is a cut formula for the gain
certified by this construction.

The output combines [SeedPayment](SeedPayment.md),
[common requests](CommonRequests.md), [cross sites](CrossSites.md)
and the [rooted forest](RootedPaths.md). For labels with disjoint neighbourhoods the extra paths for the
deficits and the tree paths compete for the same internal vertices.
Section 4 gives a family where the tree and every individual quota
fit separately. The simultaneous failure gives a linear order gain
even though every surviving old point still belongs to a maximum.

## 1. Data in one graph

Use a four-clique-free graph $G$ of order $n$, safe rank at most
$C$. Safety excludes original bare edges and triangles. Fix a
nonempty safe seed $Y$, an anchor $o\in Y$, and an independent set
$P$ outside and anticomplete to $Y$. Write $J=N(Y)-Y$ for its
external neighbours. Pay a preliminary deletion $K$ outside
$Y\cup P$ so that $J-K$ is originally safe and the following
points are isolated in it:

* bare neighbours of any seed point,
* external tips of edges inside $Y$.

For a singleton seed take $K=\varnothing$. All row tests use
the original statuses. Let $a$ and $h_i$ for $i\in P$ be
nonnegative integers satisfying, for every $B\subseteq P$,
$$
   \max_{S\text{ safe},\ Y\cup B\subseteq S}|S|
          \le C-a-h(B),\qquad h(B)=\sum_{i\in B}h_i .             \tag{1}
$$

**One source of the weights.** Fix a safe reference $R$ disjoint
from $Y\cup P$. Write $p(A)$ for minimum omissions on $R$ to
admit $A$, $r(A)$ for maximum size of an extension outside $A$,
and $F(A)=p(A)+r(A)-C$. If $F(Y\cup B)\le F(Y)$ throughout, use
$$
             a=C-|Y|-r(Y),\qquad
             h(B)\le p(Y\cup B)-p(Y)-|B|
$$
for nonempty $B$. This gives (1) by subtraction. In particular
$t_i$ disjoint blockers per label outside the common old-payment
support of [SeedPayment, §2](SeedPayment.md), disjoint across all
labels, give $h_i=t_i-1$ when $t_i\ge1$. These reservations are
in the original graph and may subsequently be deleted. The theorem
also works with directly proved conditional deficits.

## 2. The joint cut and the construction

Work outside $K$, with first steps $L=J-K$. For each physical
point $v$ outside $K\cup Y\cup P\cup L$ seeing some label put
$$
             S_v=N(v)\cap P,\qquad A_v=N(v)\cap L .
$$
In addition for each $u\in L$ adjacent to $i\in P$ make a formal
colour with $S_v=\{i\}, A_v=\{u\}$. Each colour is usable once.
The two types of root path are $Y,u,v,i$ and $Y,u,i$, with
$Y$ indicating an actual seed neighbour of $u$. A physical
colour can instead connect two members of $S_v$ via $v$.
All interiors must be disjoint. The tree uses a single abstract
root representing $Y$.

Choose any disjoint nonempty blocks $\mathcal B$ in $P$ (the
family may be empty), any $U$ containing their union inside $P$,
and $Z\subseteq L$. Count a colour once in $q$ if either

* $S_v$ meets a block and also has a point outside that block, or
* $S_v$ meets $U$ and $A_v-Z$ is nonempty.

Put
$$
        \delta=\max_{\mathcal B,U,Z}
           (|\mathcal B|+h(U)-|Z|-q).                              \tag{2}
$$
The empty test gives zero. There is an explicit four-clique-free
graph at cap at most $C$ of order at least
$$
                      \boxed{n+a+\delta-|K|}.                    \tag{3}
$$
Thus at maximum order $L(C)$ one needs $a+\delta\le |K|$.
More generally the right side of this inequality increases by
$L(C)-n$. No minimum-mark tie-break is required.

**Proof.** Use a maximizing cut. Delete $K,Z$, the counted physical
points and the first steps of the counted formal colours. Write
$J_0,J_i$ for the surviving external seed row and the surviving
neighbourhood of label $i$. For $i\in U$, $J_i$ is disjoint from
and anticomplete to $J_0$ by the second charge. Pick one
representative per block. Its row is disjoint from every other
representative row by the first charge. There is no disjointness
requirement between arbitrary label rows.

Keep all surviving old edges. Install the following simultaneously.

* Join the anchor to the representatives. For each representative
  $i$ add an ordinary site seeing $J_0\cup J_i$ and every other
  representative.
* Add $a$ sites seeing just $J_0$. For each $i\in U$ add $h_i$
  sites seeing $J_0\cup J_i$.

The sites are mutually nonadjacent. Anchor edges are bare since the
anchor's old external neighbours lie in $J_0$, and no site sees the
anchor. The extra representative contacts of an ordinary site are
bare by row disjointness and independence of the labels. All other
edges within each site's neighbourhood lie in one safe row, so no
four-clique arises and no surviving originally bare pair gains a
tip. Every requested bare neighbour and every required isolated
seed tip still has a bare site contact. This checks the union
installation, including overlaps between rows of different sites.

Take a safe output selection with old part $T$. With no site it
is originally safe. Otherwise let $B$ be all labels whose ordinary
or extra sites occur. Then $T\cup Y\cup B$ is originally safe.
Indeed all relevant bare contacts were excluded. Two points in
a requested row forming an edge would make a triangle with the
site. A triangle using two seed points loses its isolated external
tip. No other conflict can use two requested points.

If $j$ ordinary sites occur, this union adds at least $j$ points
to $T$. For $j\ge2$ every requested representative of these sites
is absent by the other sites' bare contacts. For $j=1$ either the
representative or the anchor is missing. The remaining sites count
at most $a+h(B)$. Apply (1) to get the cap bound. Counting gives
(3), possibly with a saving from duplicate deletions.

One may also thin the physical first-step lists as in RootedPaths.
For each label remove common neighbours with $J_0$ first. In the
remaining two rows project each obstruction to a crossing edge:
an original bare edge, a triangle, or an edge violating required
isolation in the union. Keep the chosen links in the lists. Formal
colours are unchanged. Each surviving union for $i\in U$ is now
legal by the same proof, even if there are harmless crossing edges.
The isolation requirement here includes seed tips. In this variant
use the initial rows after $K$ for the projections.

## 3. What the cut forces simultaneously

**A fully disjoint fan.** Choose any $D\subseteq P$ whose members
have pairwise disjoint neighbourhoods outside $K\cup L$. Demand
$h_i+1_{i\in D}$ root paths to each $i\in P$. Write $s(D)$ for the minimum
shortage with disjoint interiors. Then (3) holds also with
$s(D)$ in place of $\delta$.
Use a network with a unit capacity per first step and per colour,
links from a step to the colours listing it and from those colours
to their labels, and these demands at the labels. Unrestricted
links have capacity larger than total demand. Integral flow and
min-cut give the shortage as the maximum over $U,Z$ of
$$
 h(U)+|D\cap U|-|Z|-
 |\{v:S_v\cap U\ne\varnothing,\ A_v-Z\ne\varnothing\}|.
$$
Here the first steps and colours are unit-capacity nodes, split
into input and output. Equivalently, for the labels $U$ to be
separated from the source, remove first steps $Z$ and pay for
each remaining colour reaching $U$. Formal colours use only their
one physical first step.

For this flow cut take the representatives $D\cap U$ and delete
the charged colours and first steps as in §2. The construction
needs disjointness only between these representatives, even
if their rows meet nonrepresentative rows. When all physical colours have singleton label
sets and $D=P$, (2) equals the flow shortage since singleton
blocks on $U$ attain the largest possible block count without
any crossing charge.

**Direct consequences.** At maximum order take a singleton seed
$o$, with no preliminary deletion. For any nonadjacent $i$, let
$f$ be the deficit of the largest safe set containing both $o,i$.
Then there are at least $f+1$ internally disjoint paths of length
two or three between them, even with the projected lists. Indeed
take $h_i=f$ and $D=P=\{i\}$.

More generally, for independent labels anticomplete to $o$ and
with disjoint neighbourhoods outside $N(o)$, take $D=P$. Under the
payment hypothesis in §1, if each label $i$ has $t_i$ disjoint blockers
on the reference outside the old-payment support, all reservations
disjoint across labels,
then the **full** $t_i$ paths per label are required simultaneously.
The extra unit per label recovers the subtraction in $h_i=t_i-1$.
Equivalently a short flow either gives the order gain or supplies
an extension raising $F$ when those reservations exist. This
does not assume that a singleton seed maximizes the score.

**A partition formula with overlapping neighbourhoods.**
Fix $Z$ before routing. Allow reuse of surviving first steps but
never of colours. Ask for a spanning tree and $h_i$ additional
root paths at each label. Count a missing tree edge or bonus
path as one unit. If $s_Z$ is the minimum shortage under this
relaxation, then
$$
                     \delta=\max_Z(s_Z-|Z|).                       \tag{4}
$$
Indeed a cut with blocks $\mathcal B$ requires that many tree
edges across the partition, up to missing edges. These edges and
the bonuses to $U$ require distinct counted colours. For the
converse make the graph on labels and root with all allowed
coloured tree edges using the surviving steps. Add $h_i$ new
leaves per label, each joined only to the root in every colour
able to reach $i$ from a surviving step. A rainbow forest on this
augmented graph corresponds to the relaxed packing.

For any partition first consider its restriction to the old
vertices. The nonroot parts give the blocks. Let $U$ contain
their union and all labels with at least one new leaf outside
the root part, and no others. Each counted colour crosses the
augmented partition, via an old edge or via a leaf. The number
of parts minus one is at most $|\mathcal B|+h(U)$. Thus the
maximum partition shortage is at most the maximum over the
cuts in (2) before subtracting $|Z|$. The rainbow forest
criterion of [TreeContacts, §3](TreeContacts.md) gives the
required forest, by adding this many universal dummy colours
and then dropping them. This proves (4).

For overlapping rows (4) does not assert a single disjoint tree
plus all bonuses. In particular thinning first-step incidences
by the uncrossing in RootedPaths needs care. A colour confined
to the root part of one test can touch its extra quota labels
and have all its steps deleted there. The union can then charge by crossing and the intersection by an extra quota request. For example
on labels $i,j$ take $S_v=\{i,j\}$ and one step $u$. In both
tests use $U=\{i,j\}$. Use no blocks and $Z=\{u\}$ in the
first, one block $\{i\}$ and no deletion in the second.
The union-block and intersection-block tests charge twice
against one old payment. We do not need that uncrossing.

## 4. A common bottleneck invisible to individual quotas

For every $t\ge2$ take an anchor $o$ and two labels $x,z$, each
of these three points with a private leaf. For each label $i$
add $t-1$ internally disjoint five-edge paths
$o,a,b,c,d,i$ with fresh interiors. Also use $t$ separate
triples $g_j,u_j,v_j$ with edges
$$
            og_j,\quad g_j u_j,\quad g_j v_j,\quad u_j x,\quad v_j z .
$$
Give each point of each triple a private leaf. No further edges
are present. The graph is triangle-free, so safety is independence.
Each hub or triple point together with its leaf contributes at most
one, and each long interior at most two. Choosing all leaves and
$a,d$ on all long interiors attains
$$
                           C=3+3t+4(t-1)=7t-1 .
$$
Through $o$ and any label set $B$ the optimum is exactly
$C-(t-1)|B|$. Each long path with both ends selected loses one
interior point, and there is no other loss by choosing the leaves
of all unused hubs and all triple points. Thus $Y=\{o\}$ has
$a=0$ and each $h_i=t-1$. In fact the displayed maximum of leaves
and end contacts serves as $R$ in §1. Inserting $o$ costs
$1+2(t-1)$ and each added label costs a further $t$. Consequently
$F$ is constant on the indicated extensions of the seed.

The only root paths of length at most three use the triples.
Each label individually has the required $t$ paths, and one
ordinary path to each label can be routed together. All $2t$
demands compete for the same $t$ first steps. The cut deleting
these $g_j$ gives gain $t$ by (3), using the two ordinary sites
and $2(t-1)$ bonus sites. After this deletion every remaining
old vertex is still in a maximum. For the long interiors use
either alternating pair with all hubs absent. To use a single
hub choose compatible interior pairs, and to use any remaining
triple point keep the hubs absent and replace its leaf.
Thus no individual unconditional copy works even after the
common deletion. Clearing the entire closed neighbourhood of
$o$ costs $3t$ and leaves rank $C-1$ (remove $o$ from a maximum
through it), so the same $2t$ sites would not pay that bill,
even crediting $M(1)=2$ for large $t$.

The family is below Ramsey order. The order gain and routing
requirements are symbolic. It remains open whether an actual
first failure must supply a deficient joint cut for some seed,
quotas and admissible projection. A high comparative payment
alone does not supply (1) with large quotas.

[Checks](deficit_routes.py) compare the cut formulas with direct
packings and verify the constructed order gains.
