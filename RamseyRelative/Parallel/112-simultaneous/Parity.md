# 112 · Coordinated erasure beyond terminal spoke parity

**Paper results.** A terminal odd cycle in [Upper §1](Upper.md)
need not obstruct the transfer. A batch of spoke deletions can work
even when no individual centre can start. Section 2 gives a sufficient
condition for the requested **common one-point cover** by this method.
Section 3 uses global mark minimality to get a stronger obstruction
on the private side alone, with no hub singleton hypothesis.

Specifically, let $d_D(e)$ count triangles through an edge in $G[D]$.
For a private candidate $t$ let $P_t$ here denote its protected
**pairs** as defined in §3, unrelated to the extra singleton set
in README §1. In a minimum-marked failure one necessarily has

$$
 \sum_{e\in E(G[D])\setminus P_t} (d_D(e)-2)_+ \ \ge\ 10 .
$$

In fact the ten units have to occur in one connected collection of
triangles containing a protected pair. The witnesses are counted
**within that collection**. The same bound holds after the allowed
preliminary erasures, using the current support. In particular,
however many odd link cycles occur, a private obstruction confined
to unprotected edges of triangle degree at most two is impossible.
The proof also excludes a collection in which one vertex meets all
triangles external to the private neighbourhood, regardless of degree.

These are necessary conditions. I have not excluded dense collections
satisfying all of them.

## 1. What may be erased together

Use the fixed graph, minimum rows, $J=\varnothing$, $D,A,B,Q,W$,
legal restricted rows $S,U$ and $D_0$ of [Upper §1](Upper.md).
In particular $s_u$ can be at 6, $f=s_x$ is reserved for the free
row when in $W$, and the same shared witness $z$ may be used to
enlarge $S$ as there. The independent free row is at sites 0 and 3.
Assume the same safe cap $C$ and global mark minimum at the original
order. Only order-preserving comparisons are used here.

Let $P$ be pairs that must stay edges and become bare. Work on the
graph induced on $D$, or on its current version after earlier
safety-preserving erasures that have kept $P$. On a family of triangles
call an edge protected if in $P$ and free otherwise. Use a partial
signing of the edges occurring in that family, with two rules.

* Every triangle with a signed edge has both signs.
* No protected edge has sign $+$.

A blank is allowed. Erase all positives together. On the actual
current family of all triangles, every negative edge becomes bare,
since every triangle through it loses an edge. Each lost triangle
has a retained bare edge. No bare edge was erased. Consequently
every safe set afterwards was safe before the batch. All protected
edges survive. This is the partial-signing descent of
[111, Returns §4](../111-synthesis/Returns.md) with a restriction
on the signs of the targets. An individual deletion inside a batch
need not preserve safety.

One may start with the terminal graph from Upper §1. Recompute
triangles after each batch. Previously bare targets remain bare.
Equivalently fill blanks using a signing on the remaining all-blank
triangles. Previously split triangles stay split. Stop when no
nonempty signing obeying the two rules exists. This takes finitely
many steps because a nonempty signing on occurring edges removes
at least one triangle. Triangles are connected here by chains sharing
**edges**. Different components can be treated independently.

### The transfer after a batch

Retain the conflict definitions of the original host throughout.
A pair in a true conflict that was erased as an edge could still
be selected. This is why the target signs are restricted. One may
initially omit conflicts that occur in no admissible selection of
[Supplement §1](Supplement.md), using the family **before** any
free row is imposed.

After the batches, complete missing unsupported $B,H$ pairs using
the current exterior as in Upper §1. Here and below unsupported
means having no common neighbour. Independence of each class implies
that no triangle uses two added edges, and the support test excludes
a triangle using just one. A protected pair already made bare cannot
regain support. Every row used below is legal already on the original
exterior. Only points in $W$ are added to the prescribed groups,
so completion cannot introduce a site triangle. The graph with
fifteen sites is $K_4$-free, has the original order, and has strictly
fewer marks since all remaining marks were old and $yv$ disappeared.

By global minimality, for **each** choice of free row some selection
exceeds $C$. Its exterior part lifts through completion and all the
batches to intrinsic safety on the original $D$. The ordinary payment
and four remaining lists in [Guard §1](../../JointRepair/Guard.md)
therefore apply unchanged. As in [README §2](README.md), one gets
an admissible selection of size $C-3$ avoiding the free row and
blocking each quartet. No such selection contains a protected pair
that became bare. This uses the same edited graph for every free row.

## 2. A joint upper bound

Take $P$ to be the true pair conflicts of $a,t$ in $D_0$ disjoint
from $\{b,f\}$ as in Upper §1. Assume all surviving singletons also
meet $\{b,f\}$. For a nonempty collection $\mathcal T$ of current
triangles let $F(\mathcal T)$ be its set of occurring free edges,
$d(e)$ its triangle degrees and $n_i$ the number of its triangles
with exactly $i$ protected edges. Here $i\le2$ because each label's
link is triangle-free and contributes at most one edge per triangle.

**Joint criterion.** It suffices that no connected collection meeting
$P$ satisfy all three conditions

1. Every free edge has $d(e)\ge2$.
2. $|\mathcal T|\ge |F(\mathcal T)|+1$.
3. The triangle versus free-edge incidence matrix has independent
   columns over the reals.

In particular one can use the simpler sufficient test that every
such collection with minimum free degree two or more has
$$
 \sum_{e\in F(\mathcal T)} (d(e)-2) < n_0-n_2+2 .
$$
Indeed the left side equals
$2(|\mathcal T|-|F(\mathcal T)|)+n_0-n_2$.
Under the criterion coordinated erasure makes all targets bare.
Then $b$ covers the conflicts of both labels off $f$ on all the
resulting admissible selections. This is the desired common cover
under the stated hypotheses.

**Proof.** Otherwise at termination a component contains a still
supported target. It admits no nonempty signing satisfying §1, since
one could extend such a signing by blanks. Inside it choose a
smallest nonempty subcollection containing a protected edge and
itself admitting no nonempty such signing. Call it $\mathcal T$.
This minimization is a combinatorial argument on triangle families.
One need not realize a subcollection by an induced subgraph.
It is connected, since each component separately inherits the
absence of a signing.

If a free edge occurs just once, remove its triangle. If some
protected edge still occurs, minimality gives a nonempty signing
of the remaining family. Extend it over the removed triangle by
giving the unique free occurrence the opposite sign to a signed
edge there if needed, or leave it blank if untouched. If no
protected edge remains, sign a protected edge of the removed
triangle negative and the once-occurring free edge positive,
leaving the rest blank. Both cases contradict the choice.

For the matrix assertion, any nonzero vector in the free-column
kernel gives a signing by its signs, with zeros blank. Each touched
triangle has entries summing to zero and thus both signs. So the
columns are independent. If the matrix were square, assign value
$-1$ to an occurring protected edge, zero to the other protected
edges and solve for the free entries to make every triangle sum
zero. Again the signs work. Thus the inequality is strict in the
required direction. This proves the criterion. $\square$

For the final contradiction to minimality use the private switch
of Upper §1. If both $b,f$ are needed and adjacent, they both see
$t$. Guard $b$ and all true remaining partners of $f$ at $t$.
These points lie in $T_{tf}$ and none belongs to $B$ since
$f\in R\cap N(x)$. Otherwise the needed points themselves form
an independent guard. Omit $f$ throughout when it lies in $H$.

## 3. Ten excess incidences are forced on the private side

Fix **any** eligible $t$ and the same restricted rows as before.
Take $P_t$ to consist only of true supported private pairs in
$D_0$ avoiding $b,f$. The admissibility restriction of §1 is
again optional. One can also omit the exception $b$, or both
exceptions, by protecting more pairs. Use no assumption about
hub singletons.

The only private singleton conflicts are bare neighbours of $t$.
They belong to $W$ off $A,Q$ and are isolated in the ambient
link of $t$. Put all such points still in $D_0$ in the free row
in addition to the switch in §2. They create no adjacency with
any other chosen $t$ contacts. In applying the switch, count only
points needed for pair conflicts. Thus if every protected private
pair becomes bare, the private quartet returns, contradicting §1.

It follows that **for every** allowed preliminary erasure keeping
these targets and every maximal coordinated erasure respecting them,
there is a surviving component with a collection $\mathcal T$ as
in the proof of §2. In particular this applies if the preliminary
moves were the joint moves of Upper §1. Fix that collection and put
$Z=D\cap N_G(t)$, with $O=D\setminus Z$. Members of $P_t$ have
both ends in $Z$. Since $G[Z]$ is triangle-free, $n_2=0$.

### A signing if the exterior triangles have a common vertex

Call triangles entirely in $O$ exterior triangles in this subsection.
They cannot all meet a single vertex $r\in O$. Otherwise use the
following signing on the occurring edges.

* Inside $Z$ use negative signs.
* Inside $O$ use positive signs exactly at the edges incident to $r$.
* Across the two parts use positive signs except on $ux$ with
  $u\in O\setminus\{r\}$ and $x\in Z$ both adjacent to $r$ in
  the original graph. Give those edges negative signs.

The letters $u,x$ in this rule are dummy endpoints. An exterior
triangle is split at $r$. A triangle with one vertex in $Z$ and
containing $r$ has a positive edge at $r$ and a negative opposite
edge. In such a triangle missing $r$ the internal $O$ edge is
negative, and two negative cross edges would give a four-clique
with $r$. With two vertices in $Z$ the internal edge is negative
and the same four-clique argument forbids two negative cross edges.
All protected edges have the required sign. If there are no exterior
triangles, simply use negative signs within parts and positive
across. Both signings contradict the defining property of
$\mathcal T$.

### Counting triangles without a protected edge

We claim $n_0\ge8$. Every edge of an exterior triangle is free and
occurs in another triangle of $\mathcal T$. Any triangle containing
such an edge has at most one point in $Z$ and hence no protected
edge.

If two exterior triangles are vertex-disjoint, their six edges need
six distinct other triangles. Indeed a triangle cannot share two
edges with a different triangle, or contain edges from two disjoint
triangles. This gives eight.

Otherwise all exterior triangles meet pairwise but have no common
vertex. Some two meet in just one vertex. To see this, if all
intersections have size two, take $abc,abd$. Any third triangle
missing $a$ or $b$ would have to contain $cd$, giving a four-clique.
Hence there would be a common vertex. Now take two triangles meeting
just in $a$ and a third avoiding $a$. The third takes one vertex
from each of the first two, say $b,c$, and a fresh vertex. Taking
two from either would give a four-clique with $a$. Thus the three
triangles have the form
$$
 abx,\qquad acy,\qquad bcz
$$
with six distinct vertices (local notation). Their six edges
incident with $x,y,z$ each need another triangle. No such triangle
can serve two of the six edges. Using two from one triangle would
repeat it. Using two from different triangles requires their shared
central vertex, giving for example $axy$, an exterior triangle
disjoint from $bcz$. This contradicts pairwise intersection.
So this case gives at least nine.

Combining with §2 proves
$$
 \boxed{\displaystyle
 \sum_{e\in F(\mathcal T)}(d(e)-2)
 =2(|\mathcal T|-|F(\mathcal T)|)+n_0\ge10 .}
$$
Enlarging the graph and counting positive parts only gives the
introductory bound. The computation must use the same protected
set when passing to a larger graph. In particular in the current
graph some **unprotected** edge has at least three distinct tips.
If every free edge has at most three tips, at least ten different
free edges must attain three in this one collection.

### More local restrictions on the same collection

For any cut that crosses no protected edge, form a graph whose
vertices are the occurring crossing edges and join two when they
belong to a common triangle in $\mathcal T$. Every component of
this graph contains an odd cycle. Otherwise sign just the crossing
edges in a bipartite component by its two colours. Each touched
triangle contains exactly two crossing edges, which split it.
This would be a forbidden signing. In particular at every occurring
vertex of $O$ every link component built from these triangles
contains an odd cycle. This also applies to the cut $Z,O$.

A useful certificate for checking a proposed remaining collection
is a real weight on its triangles whose sum at each free edge is
zero and whose sum at **every** protected edge is strictly positive.
Such a weight is necessary. Project each protected column of the
triangle-edge matrix orthogonally off the span of the free columns.
Zero cannot belong to the convex hull of the projected columns.
Otherwise the convex coefficients, negated on the protected edges,
extend by free entries to a nonzero kernel vector of the allowed
signs. The point of this compact convex hull nearest zero has
positive inner product with each projected column (differentiate
squared distance along each segment from the nearest point).
It is the required weight. This condition alone is not sufficient
for the absence of a signing.

## 4. An exact parity control

Use the icosahedral graph as a local exterior test. Take rings
$u_i,v_i$ for $i$ modulo five, with edges between consecutive
points in each ring, edges $u_iv_i,u_iv_{i-1}$, and two nonadjacent
poles each joined to its entire corresponding ring. Protect the ten
ring edges. They can be the two link families of two further
nonadjacent labels attached separately to the rings. This is a
test of the erasure step only.

Each pole link is a five-cycle. At $u_i$ the cyclic link order is
the upper pole, $u_{i+1},v_i,v_{i-1},u_{i-1}$. The lower ring has
the reversed version. Hence the graph is $K_4$-free and every
single-centre link is connected and odd. The rule in Upper §1
cannot even start. Every triangle nevertheless has exactly one
ring edge. Sign the rings negative and all other edges positive.
The batch leaves exactly the two bare five-cycles, so **all ten**
targets become bare. This also works with only one ring protected.

## 5. Scope

These are paper arguments, including the explicit control. No
finite-order search, new Lean theorem or computational assumption
is involved. The partial signing method and kernel test build on
[111, Returns §4](../111-synthesis/Returns.md) and
[Minority §1](../../JointRepair/Minority.md). The target sign
restriction, joint criterion, private count and exterior signing
are used here on the actual $D$ after the specified changes.

A full solution still needs to rule out the collections in §3
in a minimum-marked first failure or bypass them with another
return. Global minimality supplied the compulsory selection after
each batch. It does not directly assert that an arbitrary induced
exterior admits a signing. The common cover in §2 additionally
requires the singleton test there. No implication from existence
of a dense collection to actual simultaneous failure is claimed.
