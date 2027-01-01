# Splitting the cap across overlapping bags of conflicts

The obstruction in [CommonSites](CommonSites.md) uses incompatible
choices across many exteriors. Here is a sufficient condition for
one simultaneous allocation, using original conflicts alone. It
also gives a Ramsey lower bound on the cost of destroying all
local failures of the condition. No asymptotic estimate is needed.

## 1. An exact allocation theorem

Freeze the bare edges and triangles of a four-clique-free graph.
Use any family of vertex bags covering the vertices, with each
forbidden clique contained in at least one bag. Assign each clique
to one or more containing bags. A local selection avoids the
cliques assigned there. Thus a global selection is safe exactly
when all its restrictions are locally safe. In particular an
intrinsically safe selection on any subset of a bag is locally
safe, even when a surviving edge has lost its last tip.

Write the bags as $X_i\cup U_i$, where $X_i$ are the private
vertices and $U_i$ are drawn from the shared vertices $U$.
One may also designate private vertices as terminals in $U$ with
just one allowed bag. For $A\subseteq U$ put
$$
 a_i=s_i(X_i),\quad f_i(A)=s_i(X_i\cup(A\cap U_i))-a_i,\quad
 r_i(A)=|A\cap U_i|-f_i(A),
$$
where $s_i$ is local rank. Both increments are zero or one.
Let $c$ be the actual global safe rank and $D=c-\sum a_i$.

**Theorem.** If every $f_i$ is supermodular, there is a partition
$U=\bigsqcup A_i$ with $A_i\subseteq U_i$ such that
$$
                 \sum_i s_i(X_i\cup A_i)=c.                         \tag{1}
$$
The partition works for all global selections at once. In fact
$$
 D=\max_{W\subseteq U}\left(|W|-\sum_i r_i(W)\right)                 \tag{2}
$$
holds even without supermodularity.

To prove the lower bound in (2), take local optimizers on $X_i$
with the allowed terminals $W\cap U_i$. Keep their private parts.
Keep each terminal in $W$ only if every incident bag chose it.
The loss from $W$ is at most the sum of the local omission counts.
These counts plus the local private deficits sum to $\sum r_i(W)$.
For the reverse bound take the actual terminals of a global maximum.
Then $r_i(W)$ is at most its private deficit in bag $i$.

Under the hypothesis the normalized monotone submodular $r_i$ with
unit-bounded increments are matroid ranks, with loops off $U_i$.
By matroid union, the largest union of disjoint independent sets
has size $\min_W(|U-W|+\sum r_i(W))=|U|-D$. Assign each such set
to its bag at zero rank increment. Distribute the remaining $D$
terminals arbitrarily to incident bags. This costs at most $D$,
and restriction of a global maximum gives the matching lower bound.

Here is a short justification of the union step. Add one uniform
rank-$D$ matroid, so every set has rank sum at least its size.
For any such list one can partition the ground set into independent
sets by induction. If a nonempty proper set is tight, first partition
it by restriction. Each part is a basis there for its matroid.
Contract the tight set in all matroids and partition the rest,
since subtraction of the tight equality preserves the inequalities.
Lifting works with the chosen bases. Otherwise assign any element
to a matroid where it is a nonloop, contract it there and delete
it elsewhere. Every nonempty remaining set had slack at least one.
The empty and singleton cases are immediate. These operations use
only the rank formulas for restriction and contraction
$r_{/B}(A)=r(A\cup B)-r(B)$, which preserve the rank axioms.
The reverse bound follows by counting inside and outside $W$.

## 2. The Ramsey price, including interior deletions

Now take a least failing cap $C$, order $n>M(C)$ and rank $C$,
where $M(j)$ is the maximum triangle-free order at independence
number at most $j$. Smaller-cap comparison applies to every induced
subgraph at rank below $C$. Define $K(j)=M(j)$ for $0\le j<C$
and **$K(C)=n$**. For the original bag system let
$$
 P=\min_{\sum c_i\le C,\ c_i\ge0}
       \max_{J\subseteq [m]}
       \left(\#\{v:\text{all bags of }v\text{ lie in }J\}
                       -\sum_{i\in J}K(c_i)\right),                 \tag{3}
$$
with integer caps. This is the minimum number of unassigned
vertices when each point can use any incident bag and bag capacities
are $K(c_i)$. For fixed caps clone the slots and use Hall deficiency.
The formula includes the empty $J$. The endpoint allocation costs
$n-\max_i|X_i\cup U_i|$, since all other bags have capacity zero.
For interior allocations $J=[m]$ already charges at least
$n-\sum_i M(c_i)$. In particular $P>0$ whenever no bag is the
whole graph, by disjoint union of triangle-free extremizers.

Delete any $Z$, keep the same memberships and drop exactly the
assigned cliques meeting $Z$. Recompute local ranks, retaining
original bare status. If every remaining gain function is
supermodular, (1) partitions the survivors at total cap at most
$C$. Each part has intrinsic rank at most its local rank.
Consequently
$$
                              |Z|\ge P.                             \tag{4}
$$
In particular one cannot silently use smaller-cap comparison on
a sole surviving cap-$C$ piece. This is the reason for $K(C)$.

For an ordinary separator $U$ between two nonempty private parts
$X,Y$, use bags $X\cup U,Y\cup U$. Then (3) becomes
$$
 \min\left\{|X|,|Y|,\min_{1\le j<C}
  \max\{n-M(j)-M(C-j), |X|-M(j), |Y|-M(C-j)\}\right\}.
$$
If deletions leave a private vertex on each side, only the inner
minimum is needed. This restriction applies throughout a sequence
deleting terminals alone. Unlike a bill for covering all crossing
contacts, (4) charges the destruction of a specific rank defect.

## 3. What must survive below price

Failure of supermodularity gives one bag, terminals $x,y$ and
other terminals $A$ there such that, writing $B=X_i\cup A$ in the
remaining system and $q=s_i(B)$,
$$
       s_i(B+x)=s_i(B+y)=s_i(B+x+y)=q+1.                            \tag{5}
$$
Indeed this is the only violating elementary square for unit
increments. Pick **any** optimizers $L,R$ on the first two
extensions. They contain $x,y$ respectively. On $L\triangle R$
draw one edge per assigned forbidden clique inside $L\cup R$,
joining any two of its points on opposite differences. Both
differences are met since $L,R$ are locally safe.

In **every** such projection $x$ and $y$ are connected. Otherwise
interchange the two colours on the component of $y$ while keeping
$L\cap R$ on both sides. Both outputs are still locally safe,
since the chosen edges still cross. One is in $B+x+y$ and the
other in $B$, of combined capacity $2q+1$ against $2q+2$ points
counted with multiplicity. Thus there is an odd simple path.
Every edge belongs to a real assigned clique, with any third
vertex present in this same union of optimizers.

For any initial $Z$ the union of a maximal packing of vertex-disjoint
odd terminal paths with interiors private to a single bag costs
at least $P-|Z|$ vertices in the remainder. Indeed split the
odd path just proved at all intermediate terminals and keep an
odd segment. Delete packed path vertices and reapply (4) if the
bill is still short. One may use the graph of all pairs in
surviving assigned cliques, even dropping triangles as soon as a
tip disappears. Equivalently a transversal of all such paths in
the initial pair graphs costs at least $P-|Z|$. A greedy packing
can insist on segments from actual successive (5) witnesses.
Their third vertices need not be disjoint. If $U$ is independent,
each segment uses at least two private vertices. With possibly
adjacent terminals a one-edge segment is allowed.

## 4. Scope

For example, independent terminals separating pieces whose pair
graphs are bipartite with all incident terminals on the same shore
in each component permit (1). The rank test can go further.
Take a path $x-a-b-y$ with private leaves at $a,b$, and a second
bag with private centre $z$ joined to $x,y$. All edges are bare.
The first gain is $|A|$ by using the leaves, and the second is
$(|A|-1)_+$. The odd path in the first bag has no rank defect.
Removing the two leaves gives the five-cycle obstruction. Each
bag alone can keep at most one terminal at zero cost, and in the
path bag even one costs one. The global rank is two while the
least partition sum is three. Thus (2) alone cannot justify
allocation. Neither example has first-failure order.

This converts a local exchange property into an actual smaller-cap
comparison. It does not produce the required bags in every first
failure. In particular assigning many overlapping tip-class contacts
to bags can leave almost every point shared, permitting single-edge
odd paths. The unresolved step is to force low **rank-defect**
deletion cost for some cover at its own price (3).

[Checks](bag_allocation.py) exercise the rank identity, allocation,
projection and deletion price on finite controls.
