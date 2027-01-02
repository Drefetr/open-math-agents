# Ramsey placement at the selected hub

Use **exactly** the graph and hub of [TopComponents](TopComponents.md).
Their full rooted tree is available throughout. A template now needs
only to **tie** the old order. Its rows can contain edges from several
different links. Every test below uses intrinsic safety in one remainder.

Write $G$ for the maximum-order four-clique-free graph of safe cap $C$
with $L(C)>M(C)$. Safety excludes triangles and edges without tips.
Recall the optimizing choices. Minimize the highest homomorphism type
$\lambda$ of a nontrivial connected link component in the fixed linear
extension. Then minimize the number of distinct nonempty profiles
$T(v)$, then their multiplicities sorted smallest first, lexicographically.
A profile consists of all physical edges of the link components of type
$\lambda$. The hub $h$ belongs to a smallest nonempty class $A$.

Delete $h$ and any $k$ further vertices. Write $H$ for the induced
remainder and $q=k+1$. Compute $T_H$ using the **old** threshold.
Equal old profiles give equal residual profiles. Indeed restrict their
edge sets to surviving endpoints and keep just components at threshold.
Components below threshold cannot rise, by the inclusion homomorphism.

## 1. Rows from several surviving links

A row $R$ in $H$ can contain isolates. For each nontrivial component
of $H[R]$ require that it be a whole component of the link in $H$ of
some surviving vertex, its source. Sources can differ by component.
Require the edges of the threshold components of $H[R]$ to be either

* empty, or
* exactly $T_H(i)$ for a surviving representative $i\notin A$.

In the second case require $i$ not to be a nonisolate in **any** row
of the installation. An independent pool of sources with representatives
among those sources suffices. More generally a representative need only
avoid the nonisolates. A full row $N_H(i)$ works alone for every
$i\notin A$.

Choose a triangle-free graph $J$ on $q$ positions. Assign such rows
$R_v$ with disjoint rows on adjacent positions. Attach the positions
to their rows and keep $J$ and $H$. Write $T$ passes $R$ if it misses
the isolates of $H[R]$ and contains no edge of $H[R]$.

**Placement theorem.** For every such installation some nonempty
independent set $U$ in $J$ and one intrinsically safe $T$ in $H$ satisfy
$$
         |T|\ge C+1-|U|,\qquad T\text{ passes every }R_v,\ v\in U.  \tag{1}
$$

Indeed every row is triangle-free and all its edges have tips in $H$.
Template edges stay bare and no four-clique arises. Exterior safety is
unchanged even for selections omitting all sites. The safe excesses are
therefore described exactly by (1).

Here is why an excess must exist. At an exterior point $w$ a new
link edge from a site comes from just one component of its row.
In the link at $w$ the site duplicates the source $b$ of that
component, with **all** its neighbours in this link. Indeed these
neighbours are $N_H(w)\cap N_H(b)$ and the entire component was
taken. A site incident only as an isolate adds no link edge.
There are no link edges between sites. Mapping these duplicates back
shows that no component rises in type, and retaining the old link
shows that each old nontrivial component keeps its type.

In particular equal residual profiles still give equal new profiles.
For a new top edge at $w$ duplicating $bz$, equality at $w'$ gives
the same old top edge $bz$ there. Then $w'$ is in the same chosen
component of the link at $b$, via $z$. Thus the new edge occurs at
$w'$ too. Apply the argument in both directions. Empty profiles stay
empty. At a site the threshold profile is exactly the prescribed one,
since template neighbours are isolated in its link. A designated
representative retains that exact profile by the nonisolate restriction.

Hence no old class splits and every new nonempty profile is accounted
for by a surviving old class. At cap $C$, order equality would force
the same threshold and all classes to persist separately. But the
class $A$ lost $h$ and gains no site. This contradicts minimality of
the smallest multiplicity, proving (1).

## 2. Consequences for actual maxima

For $k=0$ every allowed row passes on an intrinsic $C$-set of $G-h$.
In particular **every vertex outside $A$ lies in such a maximum**.
Use its full neighbourhood. If the vertex were missing, passing
would allow its addition. This concerns intrinsic support even on
edges which formerly had $h$ as their only tip.

More generally take independent requests $D$ and an independent
avoidance set $S$ disjoint from $D$. Suppose a single allowed row
contains $N_H(D)$, has all their bare neighbours isolated, and has
$S$ among its isolates. Then one intrinsic maximum contains all of
$D$ and misses $S$. Each missing request could be added, since its
link edges were tested. For example one may combine pairwise disjoint
anticomplete neighbourhoods with at most one nonempty residual profile
from outside $A$ and all other profiles empty, and add independent
isolates anticomplete to the union.

For $k=1$ take a single template edge. **Any two disjoint allowed
rows satisfying the joint representative condition have one row
passing on a maximum.** In particular the independent transversals
of the intrinsic maxima pairwise intersect. And if distinct $i,j$
outside $A$ occur in no intrinsic $C$-set, then
$$
                       N_H(i)\cap N_H(j)\ne\varnothing.           \tag{2}
$$
Otherwise the two full rows work together. Even if $ij$ is present,
it is bare in $H$ by disjointness, so neither representative is a
nonisolate in the other's row. The same argument forces every
independent transversal to meet both neighbourhoods. Taking two
empty rows first ensures maxima exist.

## 3. Dispersion at the inverse Ramsey scale

For an allowed row put
$$
 f(R)= C-\max\{|T|:T\text{ intrinsically safe in }H,\ T\text{ passes }R\}.
$$
For $R=N_H(i)$ this is exactly the deficit through $i$, since one may
add $i$ to any passing selection missing it. For independent rows it
is the avoidance deficit. Let $a$ be least with $M(a)\ge q$.

Any family of pairwise disjoint full neighbourhoods of vertices outside
$A$ with deficit at least $a$ has size at most $k$. Otherwise put a
$q$-vertex induced subgraph of a triangle-free Ramsey extremizer of
independence $a$ on these rows. Representatives cannot be nonisolates
in another row by pairwise disjointness. Formula (1) is impossible.

For a jointly eligible pool with $f\ge a$ give the rows any probability
weights. For $q\ge2$ put $\beta$ equal to the maximum mass intersecting
one positive-weight row, including its own index. Then
$$
                             a\beta\ge1.                          \tag{3}
$$
Indeed the same template has maximum degree at most $a$. Greedy
assignment with repetitions would otherwise avoid all earlier adjacent
rows. For $q=1$ no expensive row exists. As in
[OverlapPlacement §3](OverlapPlacement.md#3-reusing-centres-and-pricing-a-smaller-cap-remainder),
for arbitrary weights with $\eta=1-\Delta(J)\beta>0$ one has
$$
           \sum_{j=1}^{\alpha(J)}u_j
              \Pr[\text{one safe }T,\ |T|\ge C+1-j,
                   \text{ passes all }j\text{ draws}]/\eta^j\ge1,
$$
where draws are independent and $u_j$ counts independent $j$-sets.
Each sequential conditional probability is bounded by the original
mass divided by $\eta$. Apply (1) and the union bound over positions.

The saving is one site compared with strict order gain. It changes
the inverse Ramsey parameter at every $q=M(a)$, and permits exact
maximum tests even at the two-deletion boundary. This argument needs
no minimum-mark objective. It does not extend automatically to a row
gluing parts of different components or to arbitrary smaller-cap
remainders. The unresolved issue is forcing dispersed expensive rows
or turning the compulsory intersections into another reduction.

[Physical checks](hub_placement.py).
