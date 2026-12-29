# What minimum marked size forces

These are paper proofs. Assume $G$ is $K_4$-free, $S(G)\le C$, and
no graph of the same order satisfying these two conditions has fewer
marked edges. The order and smaller-cap induction are unnecessary here.
[Report 38](README.md) explains when these hypotheses hold. The auxiliary
edits below can keep some marked spokes, so they may succeed even when
two completely bare rows are unavailable. All outputs recompute marks.

## 1. Every marked pair has a real common trace

Let $ab$ be marked, $Q=N(a)\cap N(b)$ and $H=G-\{a,b\}$. Erasing just
the **edge** $ab$ strictly decreases the number of marked edges and
cannot create a $K_4$. By minimality there is a safe $(C+1)$-set in the edited graph. It must
contain $a,b$ and some $q\in Q$. Indeed no original bare edge was
erased and every lost triangle uses $ab$. Write the set as $\{a,b\}\cup T$.

Then $T$ is an intrinsic near of $H$. Any edge of $T$ with a triangle
witness among $a,b$ would still form a triangle in this set after
the edit. All its edges must therefore have witnesses in $H$.
Both $T+a$ and $T+b$ are safe in $G$. Every $q\in Q\cap T$ has both
$aq,bq$ in at least two original triangles, since neither spoke has
turned bare. In particular this is the 11 family of [§2](README.md),
and a unique triangle pins its third point. If an edge is private
(lies in exactly one triangle), the other two edges of that triangle
are not private.

## 2. Triangle incidence, equality and peeling

For each $(C+1)$-set with no bare pair, choose **any one** of its
triangles. Let $\mathcal D$ be the collection chosen. It may depend
on the whole family. Let $A$ have rows indexed by all triangles and
columns by marked edges. Give it arbitrary strictly positive real
entries on incidences, zero elsewhere.

**Theorem.** The only real vector $w$ satisfying
$$
 (Aw)_t=0\quad(t\in\mathcal D),\qquad
 (Aw)_t\le0\quad(t\notin\mathcal D)
 \tag{6}
$$
is zero. In particular $A$ always has full column rank.

**Proof.** Erase the edges with $w_e<0$. If $w\ne0$ at least one
such edge exists, as every column occurs. Every positive edge becomes
bare, since each triangle containing it has a negative edge. In each
chosen triangle either all three entries of $w$ are zero, leaving
the triangle intact, or there is a positive edge, now bare.
Original bare pairs remain bare. Thus every $(C+1)$-set is still
forbidden. This strictly reduces marks, a contradiction. The argument
applies to every designation and every positive weighting. $\square$

Call a partial assignment of signs to marked edges **split on every touched
triangle** if every triangle having an assigned edge has an edge of
each sign. No nonempty such assignment exists. One can delete the
negative edges as above, or choose incidence weights balancing the two
signs separately in each touched row. In particular this condition
does not require the assignment to extend to a full signing.

For $U$ a set of marked edges, let $\Gamma(U)$ be all triangles
containing at least one of them. Full rank gives
$$
 |\Gamma(U)|\ge |U|.
$$
Thus the average number of triangles per marked edge is at least
three whenever there are marked edges. If equality holds for $U$,
**each** $t\in\Gamma(U)$ is the unique triangle of a bare-free
$(C+1)$-set. Otherwise choose $\mathcal D$ omitting that $t$.
Solve the square nonsingular system on $\Gamma(U),U$ with right
side $-1$ at $t$ and zero elsewhere. Extend by zero off $U$ to
contradict (6). The same argument works if just the row $t$ restricted
to $U$ is outside the span of the others. In each resulting witness
$W$, deleting a vertex $x$ of $t$ gives an intrinsic top $W-x$ of
$G-x$ whenever the opposite edge has another triangle witness.
No other edge of $W-x$ can have lost its last witness via $x$.
This qualification is essential at a private edge.

**Peeling.** Delete all current private edges, and repeat. At each
step every private column has a different unique row, by full rank.
After ordering rows and columns these columns form an invertible
diagonal block with zeros below. Remove that block's rows and
columns. Exactly the triangles meeting the erased edges disappear.
No remaining column can become zero, since the lower right block
must retain full column rank for every weighting. The same conclusion
follows by solving for the removed coordinates, one block at a time
in reverse order. We obtain two consequences.

* Every remaining marked edge still has a triangle. Original bare
  edges may simply be left in place. A nonempty marked part cannot
  vanish, since each removed triangle contains at most one private
  edge and the others survive. The terminal marked part has every
  edge in at least two triangles.
* All the rank and touched-triangle conclusions hold at each layer.
  A tight family of columns there still gives witnesses in the
  **original** $G$. Solve the restricted system at that layer and
  back-substitute with zero right sides for the previously removed
  rows. This again constructs the forbidden vector of (6) if any
  one required witness is missing.

There is no cap assumption on a peeled graph. It is the matrix
property that passes to the next layer.

**Links.** Use the subgraph induced on the marked neighbours of a
vertex. Each connected component is nonbipartite. Otherwise assign
opposite signs to the spokes on its two classes, giving a forbidden
partial assignment. If a component is unicyclic, its cycle is odd.
Take $U$ to be its spokes. The incident triangles correspond precisely
to the component's edges, so equality holds and each has the
single-triangle witness above.

## 3. Forcing an edge to become bare at all its supports

For a marked $ab$, the set $Q=N(a)\cap N(b)$ is independent by
$K_4$-freeness. At $x\in Q$ let $L_x$ denote its full marked link.
Delete just the **link edge** $ab$ in $L_x$ for the next test, leaving
both endpoint vertices present.

**Theorem.** At some $x\in Q$, the components of $a$ and $b$ in
$L_x-ab$ are both nonbipartite. This holds at every peeling layer.

**Proof.** If each $x$ has a bipartite component containing one endpoint,
choose such a component and sign its spokes alternately, giving the
chosen endpoint a negative spoke. Give $ab$ a positive sign. Every
triangle through $ab$ is split. In any other triangle touched by a
signed spoke, the other spoke at that apex has opposite sign, by
the component choice. No triangle can contain two apices from $Q$.
This contradicts §2. $\square$

Thus a minimum host cannot even have a marked component with all
edge multiplicities at most two. More precisely let $R$ consist of
vertices having some connected marked link component $K$ with
$|E(K)|\ge |V(K)|+1$. The apex above belongs to $R$. Indeed after
removing $ab$ in its component there is either a cycle in a connected
graph or a cycle in each of the two pieces. Equivalently the original
component satisfies
$$
 \sum_{z\in V(K)}\big(|N(x)\cap N(z)|-2\big)\ge2.
$$
Every marked edge therefore has a common neighbour in $R$. In each
marked link component the vertices in $R$ totally dominate the
component, meaning that each vertex has a neighbour among them.
There are at least three. If only two, they must be adjacent, and
their two open neighbourhoods would be independent sets covering
the component, contrary to §2.

In fact a good signing of $G[R]$ extends to $G$. Start by assigning
arbitrary signs to ambient marked edges inside $R$ that are bare
there. Reinsert other vertices one at a time, keeping the ambient
markings **frozen** for this signing argument. Every current marked
link of an inserted vertex is a subgraph of a graph with at most
one cycle per component. Give spokes opposite signs across bipartite
components. On an odd unicyclic component omit a cycle edge, alternate
on the tree, and flip the whole tree so that the two equal spokes at
that edge oppose its already assigned sign. This splits every newly
completed triangle. Thus at a first failure $G[R]$ itself must be
noncolourable. This signing argument does not transfer any cap.

### Refinement by the four return families and lower ranks

The following stronger test uses $G$ itself. Fix $ab,Q$ as above.
For **every** nonempty $I\subseteq Q$ consider all sets
$T\subseteq V(G)\setminus Q$ with the following properties.

* $|T|=C+1-|I|$ and $T$ is intrinsically safe in **$G-I$**.
* $T$ does not contain both $a,b$ and avoids every original bare
  neighbour of every point of $I$.

The host is $G-I$, even if there are additional apices in $Q-I$.
One cannot discard those possible triangle witnesses. For each such
$(I,T)$ choose any one triangle $xcd$ with $x\in I$ and $c,d\in T$.
One exists because $I$ is independent, $T$ lifts to $G$, and $I\cup T$
is too large to be safe. Let $D_x$ collect the link edges $cd$ thus
chosen at $x$. None is $ab$.

Use literals $+c,-c$ at $x$ meaning respectively that $xc$ is kept
and made bare, or erased. Take reachability including the start in
the following directed graph, using both orders of each edge.
$$
 +c\longrightarrow -d\quad(cd\in L_x),\qquad
 -c\longrightarrow +d\quad(cd\in D_x).
 \tag{7}
$$
Call a closure inconsistent if it contains both signs of one point.

**For every designation, some $x\in Q$ has both the closure of $-a$
and the closure of $-b$ inconsistent, each on its own.** Otherwise
choose a consistent one at each apex and erase all negative spokes.
Every positive spoke becomes bare by the first rule. These operations
are compatible since $Q$ is independent. The edge $ab$ stays but
becomes bare. Each designated triangle survives or has a positive
spoke by the second rule.

To check the cap, suppose a safe $(C+1)$-set remains after the edits.
Let $I$ be its intersection with $Q$ and $T$ the rest. If $I$ is
empty no triangle inside $T$ was destroyed and no bare edge erased,
which is impossible. The set $T$ is intrinsically safe in $G-I$.
Indeed any edge inside $T$ must still have a triangle witness in the
edited graph. A witness in $I$ would violate safety, so one survives
outside $I$ and was already present in $G-I$. Also $T$ misses at
least one of $a,b$ and avoids the original bare contacts. This is
a listed trace whose designated triangle still forbids it, a
contradiction. At least one mark was lost. This proves the assertion.

For $Q=\{u,v\}$ the singleton lists are genuine tops in $G-u,G-v$
omitting the other apex. The double list is intrinsic in $G-\{u,v\}$.
There the 10 and 01 nears force designation at the blocked vertex,
00 allows either, and 11 cannot occur since the apices are nonadjacent.
In particular one may assign every shared choice to the same apex.
Inconsistency must still occur for that designation. This is a test
on one simultaneous choice of traces, with no Ramsey-gap input.

### Saving a full row when only one or two supports are difficult

Let $X\subseteq Q$ be exactly the apices for which both endpoint
components in $L_x-ab$ are nonbipartite. Put $H=G-X$. In (1) of
[report 38](README.md), use the intrinsic safe sets of $H$ **excluding**
sets containing both $a,b$. No bare batch on $X$ can pass even this
relaxed test, with rows independent in $H$.

Indeed at every $x\in Q-X$ perform the component operation in the
first proof of §3, erasing only the negative spokes. In $H$ this
makes $ab$ bare if it was still marked, since all remaining supports
are treated. Every other lost triangle has a newly bare positive spoke.
No old bare edge of $H$ is erased, since a spoke at $x$ occurring
in a triangle of $G$ cannot lose that triangle by deleting vertices
of $X$ independent from $x$. Every intrinsic safe set of the edited
remainder is consequently in the relaxed list. Independence of chosen
rows persists under erasure. Installing a passing batch there would
strictly reduce marks at unchanged cap, since $X$ is nonempty and
meets a triangle. In particular if only one support is difficult,
every independent row in its one-vertex remainder misses a top that
avoids at least one endpoint of $ab$. For two difficult supports
the identical relaxation works on both tops and nears.
