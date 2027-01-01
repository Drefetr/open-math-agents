# When every joint choice of minimum covers fails

At one and the same opening, the joint choice in
[CriticalLinks](CriticalLinks.md) can encode **proper colouring of
an arbitrary triangle-free graph with $2^d$ colours**, where $d$
is the actual intrinsic drop. Even testing all subfamilies of
growing size need not detect failure. At the target $C-d+1$
the obstruction can survive every affordable discard of labels
on that opening, with the graph approaching Ramsey order in ratio.

There is a funded repair on the whole family. It changes which
contacts become bare by omitting points **outside** the protected
edges. Section 1 gives a general test in a first failure. The
example explains why one cannot limit it to orientations of
minimum covers.

## 1. A choice on components of the supported link

Use a four-clique-free graph $G$ of safe rank $C$. Safety excludes
bare edges and triangles. Open $P\sqcup R$ with $P$ independent
of size $m$. Discard $j$ labels, retain the nonempty set $A$
of the others and delete a further exterior set $Z$. Write $V$
for the remaining exterior and $H=G[V\cup A]$. Fix a set $F$
of edges supported in $H$ but bare in $G[V]$ such that every
$H$-safe exterior set missing at least one endpoint of each
edge in $F$ has size at most $C-d$, $d=r+t$, $r\ge1,t\ge0$.
Assume that $H$-safe selections avoiding those same pairs with
$l\ge2$ labels have deficit at least $q(l-1)$ from $C$. Put
$$
                 \eta=q-2(r-1)-t\ge0.
$$

At $x\in A$ take the link on its exterior neighbours. Use $S_x$
for link edges outside $F$ with a second tip in $H$, as in
[CriticalLinks §1](CriticalLinks.md). Choose a temporary exception
set $Y_x$ of link vertices. On the nontrivial components of
$S_x-Y_x$ choose contacts as follows.

* Keep a whole component or, if bipartite, one complete shore.
* Forbid keeping both ends of any edge of $F$.
* Also keep every bare neighbour of $x$ in $H$, without exception.
  Other vertices are omitted.

These choices are simultaneous within the row. A link edge with
unique tip $x$ is **also a possible interference** if both ends
are retained. To handle this, include all link edges outside $F$
in the component graph whenever using whole components, or use
the following more precise rule throughout. For every chosen shore
point, forbid retaining its neighbour on any link edge outside
$S_x$, so that the shore point stays isolated in the row.
Bare neighbours are isolated already. We use this precise rule
below. For a simple sufficient test always use the enlarged
component graph of all link edges outside $F$.

Suppose these choices exist and
$$
                \left|\bigcup_{x\in L}Y_x\right|
                    \le q(|L|-1)-t-(r-1)|L|
             \qquad(L\subseteq A,\ |L|\ge2).                      \tag{1}
$$
For example $|Y_x|\le\lfloor\eta/2\rfloor$ suffices.
Then there is an output of cap at most $C-t$ at net loss
$$
           K=|R|+|Z|+rj-m(r-1)-M(r)+r,                            \tag{2}
$$
where $M(r)$ is maximum triangle-free order at independence cap
$r$. Thus $K<\Delta_t=M(C)-M(C-t)$ is strict funding, including
$t=0$.

**Proof.** Install the shared template from CriticalLinks, with
$r$ independent anchors in a triangle-free extremizer and all
copies of $x$ using the chosen row. The template outside the
representatives has no exterior contacts. New triangles project
to $H$, no four-clique occurs and $F$ stays bare. If at most
one label is represented, at most $r$ new points occur and
the exterior bound suffices.

Otherwise let $L$ be the represented labels. After removing
the union in (1) from the exterior selection, it can take all
of $L$ in $H$. Indeed any selected link edge at $x\in L$ has
a tip in the installation other than a copy of $x$, because
all such copies have the same row. It therefore belongs to $S_x$.
If untouched by $Y_x$, either both ends are retained, giving a
triangle, or one is isolated in the row, giving a bare contact.
Both are impossible. Original bare contacts are excluded as
well. There are at most $r|L|$ new points. Apply (1) and the
deficit assumption to get the cap. Counting gives (2).

**Component test.** Use the enlarged graph of all link edges
outside $F$ after deleting $Y_x$. Ignore its isolates and
contract each remaining component to a node. Keep all $F$ edges
between their vertices, including loops and parallel edges.
One may always shrink a whole bipartite component to a shore
since no retained edge to another component is allowed. Thus
the enlarged rule is a 2-SAT test. Choose one shore per bipartite
node, keep each nonbipartite node whole and forbid keeping both
ends of each contracted edge. This description concerns the
enlarged rule, not necessity for the output cap.

There is a simple certificate for success. In every connected
part of the multigraph require
$$
       \text{number of edges}+\text{number of nonbipartite nodes}
                   \le \text{number of nodes}.                    \tag{3}
$$
On a tree root at the nonbipartite node if one exists. Keep
the whole root and at each child choose a shore avoiding the
endpoint towards its parent. The other possibility is a single
cycle with trees attached, with all nodes bipartite. Orient
the cycle cyclically and branches outwards. Each node avoids
the endpoint of its incoming edge. This includes loops and
parallel two-edge cycles.

**Obstruction in one first failure.** Freeze $H,F$ and suppose
(2) has margin $B=\Delta_t-K>0$. Fix any $0\le h\le\eta$
and any common exterior set $Y$ of at most $h$ points.
At least $\lceil B/r\rceil$ labels must each have the following
property. After omitting $Y$ from the link and **any** further
$\lfloor(\eta-h)/2\rfloor$ or fewer points, some connected
part violates (3), and the enlarged 2-SAT system is insoluble.
Here "violates (3)" means strictly more edges than bipartite
nodes. In fact even the precise row rule must fail for these
labels.

Otherwise discard every label failing to admit the precise
rule with those allowances. This costs less than $B$ if fewer
than $\lceil B/r\rceil$ such labels exist. For the rest (1)
holds since the union costs at most $h+|L|(\eta-h)/2$.
All projections still land in the frozen $H$. If all labels
are discarded, simply install the nonanchors and use the
exterior bound. Either way this is a strictly funded operation.
Consequently there are at least the claimed number of labels
resisting even the precise rule, which implies the graph
obstruction. The labels can depend on $Y$.

There is an exact local test for the precise rule. For each
component of $S_x-Y_x$ use two Boolean flags for its shores if
bipartite, requiring at least one flag. Both true means whole.
A nonbipartite component is whole. Requiring a chosen shore to
stay isolated can equivalently be tested directly on each choice.
Indeed a row blocking every edge of $S_x-Y_x$ by retaining both
ends or a retained isolate has this component form. An omitted
point forces every neighbour in that component to be an isolate,
which forces every next point omitted. Propagating gives one shore
or a contradiction on an odd cycle. This extends the
[shore rule](ShoreCopies.md) to simultaneous prohibitions from
$F$. It is a local sufficient certificate for the output, not
a necessary condition for its cap.

## 2. Exact colouring on a family of openings

Fix $d\ge2$ and a nonempty finite triangle-free graph $J$.
Use $b\ge1$ blocks, each containing one copy of $V(J)$ as
independent labels. There are no edges between labels. Write
$m=b|J|$. Use the following disjoint pieces outside the labels.

* Use $d$ copies of the path $a,u,v,w,z,b'$ on six vertices.
  All labels see every path vertex. Give $a,b'$ one private
  leaf each. Each path edge except $vw$ gets an additional
  tip adjacent to its ends and to a private leaf of its own.
  These are the six bare leaf edges per module of CriticalLinks.
* For each nonedge between distinct labels of one block add $4d$
  disjoint four-vertex paths, with one label seeing the first
  end and the other the last.
* Use a full binary tree with the blocks as its leaves. For each
  internal node add $4d$ further four-vertex paths. All labels
  below the left child see the first ends, and all below the
  right child see the last ends. There are no other contacts.

The graph is four-clique-free by inspection of the links. Let
$p$ count four-vertex paths. Their full rank is $2p$. A path
loses one point exactly when both ends are excluded. For selected
labels $L$, let $c(L)$ count the nonedges within the selected
parts of the blocks plus the number of occupied blocks minus one
when $L$ is nonempty. This last count is exactly the number of
branching nodes in the tree spanned downwards to those blocks,
suppressing one-child nodes. Thus the path cost is $4dc(L)$.

With no labels the rank is $C_0=10d+2p$, taking all leaves and
$u,v,w,z$ in each six-vertex module. With $l\ge1$ labels the
module rank is eight each, since $u,v,w,z$ now supply two
independent points. For $l\ge2$ one has $l-2\le2c(L)$.
Indeed within any occupied block deleting one endpoint per
nonedge leaves a clique of size at most two. Summing over
blocks proves the inequality. Hence
$$
             2d+4dc(L)-l\ge(2d-2)(l-1).
$$
This proves the stated rank and the packet price $q=2d-2$.
All statements persist on adding a triangle-free Ramsey core
by a single bridge as specified in §4. Write $C$ for the final
cap including that core.

Open all labels. The drop is $d$, since the middle $vw$ in
each module becomes bare. With any nonempty set of retained
labels, all $d$ such edges are needed in $F$ to certify this
drop. Indeed on releasing one, take the full four path points
there, three everywhere else and the other full contributions.
The link at each retained label has all six path points in
$W_x$, and its $F_x$ is the same $d$-edge matching. The remaining
contacts to four-vertex paths are bare.

Take $r=1,t=d-1$. The template is an edge, giving one
representative per retained label and one nonanchor adjacent
to all representatives. In the minimum-cover construction, each
label is assigned a binary word of length $d$, recording which
of $v,w$ it omits in each module. For nonempty selected labels
$L$ let $s(L)$ count positions on which their words vary.
The largest safe order using exactly these representatives is
$$
               C-d+|L|-s(L)-4dc(L).                               \tag{4}
$$
Indeed $vw$ stays bare. Constant bits permit three middle
points, for example $u,v,z$ when all omit $v$. The contact to
$u$ is supported via $a$ even though $a$ is not selected.
Mixed bits forbid both pairs $uv,wz$ by the two types of
representative, allowing exactly two points, for example $u,z$.
These lower bounds coexist with all leaves. With no selected
labels the optimum is $C-d+1$.

**Equivalence.** The output has rank at most $C-d+1$ exactly
when the words properly colour the retained graph in each
block. For a selected edge of $J$ one needs distinct words by
(4). Conversely if $c(L)>0$, then $4dc(L)\ge |L|-1$ by the
bound above. If $c(L)=0$ the selection is a clique in a single
block, hence a singleton or an edge. Proper colouring suffices.
The words may be reused across blocks.

## 3. Repairing all blocks at once

Instead keep just $u,z$ of every six-vertex path at every label,
keeping the bare path contacts outside these modules. This is
the tree choice in §1, with the two three-point components
joined by one protected edge. Both chosen contacts are bare.
Any selected label now permits at most one of $u,v,w,z$ per
module since $vw$ is bare too. Thus (4) is replaced by
$C-d+|L|-2d-4dc(L)$, which is at most $C-d+1$ by the same
inequality. Retain every label. The output gains one vertex
and drops the cap by $d-1$. In particular
$$
                        -1<\Delta_{d-1}.
$$
The extra omissions at $a,b'$ are material. Even if both
middle contacts may be omitted instead of exactly one, keeping
all other path contacts cannot escape the colouring obstruction.
When two adjacent labels have the same completed word, they
both omit its indicated point in every module. The three-point
choice there still works, as the outer contacts retain their
supports. Complete the words arbitrarily wherever both are
omitted.

## 4. Resistance to paid label discards at Ramsey scale

There are triangle-free $J$ of arbitrarily large girth and
chromatic number. For completeness fix $g\ge3,K\ge2$, sample on
$h$ points with probability $h^{-1+1/(2g)}$ per edge. The expected
number of cycles of lengths through $g$ is $O_g(\sqrt h)$ and
the expected number of independent sets of size
$\lceil h/(2K)\rceil$ is at most
$2^h\exp(-h^{-1+1/(2g)}\binom{\lceil h/(2K)\rceil}{2})=o(1)$.
Delete one point per short cycle in an outcome with fewer than
$h/3$ such cycles and no such independent set. The remaining
graph has chromatic number greater than $K$.

Take $K=2^d$, $g$ arbitrarily large, and fix such a $J$ of
order $h_0$. Every test on at most $g$ labels is colourable
since each tested induced graph is a forest. On the full family
one must discard at least one label from **every** block.

Choose $N$ sufficiently large after $d,g,J$ and take
$C\in[N,2N]$ with $\Delta_i\le AiN/\log N$ for $i\le N/2$,
as in [DistributedAnchors §2](DistributedAnchors.md). Put
$b=\lfloor N/\sqrt{\log N}\rfloor$. The noncore has rank and
order $O(d b(h_0^2+1))=o(N)$ at fixed parameters. Complete the
rank to $C$ by a triangle-free extremizer of rank $C-C_0$, joining
one four-path point to a core point outside a fixed core maximum.
This keeps all upper and lower bounds by always using that
maximum. The graph is connected by [gluing](AdjacentClasses.md)
and the common module contacts. Its order ratio to $M(C)$ tends
to one from below by the interval bound at $C_0$ and
$O(C_0)<M(C_0)$ for large $C_0$. The parameters $d,g$ can both
grow by taking a diagonal sequence.

Now $b-1>\Delta_d$. Directly deleting the $m$ labels fails the
strict price. Discarding $j$ labels and using the minimum-cover
template costs $j-1$, so even all affordable choices at $C-d+1$
leave a whole uncolourable block. This comparison fixes the
opening and allows label discards, with no further exterior
deletions. It does not assert that other openings fail.
Indeed removing the entire noncore costs strictly less than
$\Delta_{C_0}$. These examples do not meet first-failure order.

The conclusion for a first failure is the component obstruction
of §1. A colouring obstruction to minimum covers alone does not
survive the change to bare contacts on this family. No universal
existence of the component certificate is shown.

[Checks](cover_colouring.py) test the local formula, simultaneous
assignments and budget algebra. The asymptotic proof is on paper.
