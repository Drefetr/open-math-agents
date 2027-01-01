# The price of destroying erasure witnesses

The arbitrary trace construction of [RootedTemplates](RootedTemplates.md)
does not use the bare-edge tie at maximum order. Here we impose
that tie on **all old edges at once**, without disjoint links,
twins or a lower bound on trace size. One added bare contact
can destroy all erasure witnesses only on a star forest.
Every pair of destroyed edges has a simultaneous replacement
witness. For several added contacts we obtain a common
deletion budget, and at a pivot a family of distinct original
maxima avoiding prescribed vertices.

## 1. The exchange test

Use the [maximum-order choice](DistanceRecovery.md). At safe
cap $c$ maximize order, minimize marks, then minimize bare
edges. Optionally break remaining ties by maximizing the
sum of squared bare degrees. Safety excludes bare edges and
triangles, with statuses in the actual graph. At the least
failure use $L(C)$, without assuming excess one.

Let $Q$ be any set of $q$ new edges, **all bare in $G+Q$**.
For example take a triangle-free template on independent
labels with disjoint neighbourhoods. More generally their
links need only be disjoint across template edges. There
are no new triangles. Let $E_0$ denote the original bare
edges. For every $(c+1)$-set $S$ containing no triangle
of $G$ and no edge of $Q$, record
$$
                   R(S)=E_0\cap\binom S2 .
$$
Each record is nonempty by the original cap. Let $\mathcal R$
be the distinct records, optionally retaining only those
minimal under inclusion. Then for $X\subseteq E_0$
$$
 s(G+Q-X)\le c
 \quad\Longleftrightarrow\quad
                 \nexists R\in\mathcal R:\ R\subseteq X.          \tag{1}
$$
Indeed deleting bare edges changes no triangle or other edge
status, and any excess has an excess of size exactly $c+1$.
Thus, writing $\alpha$ for maximum size containing no record,
$$
                        \alpha(\mathcal R)\le q .                 \tag{2}
$$
Otherwise (1) gives strict bare descent at unchanged order,
cap bound and marks. If equality occurs, **every** deletion
attaining it gives another graph with the first three
extremal properties. It need not preserve the optional tie.

For an inclusion-maximal affordable deletion $X$ (meaning
no record contained), every $e\in E_0-X$ has a private
record $e\in R_e\subseteq X\cup\{e\}$. All these records
are distinct. Moreover, for every original marked edge $e$
there is a safe $(c+1)$-set in $(G+Q-X)-e$ containing both
ends and a tip of $e$. Indeed otherwise the mark count falls.
The only possible violations in $G+Q-X$ are triangles through
$e$. This uses recomputed support even on the other two sides.
In particular with $X$ empty, **every marked edge has an
original erasure witness avoiding the whole template**.

## 2. Joint failures on the old edges

Call an old bare edge defective for $Q$ if every original
$(c+1)$-witness after erasing it contains a template edge.
This is precisely absence of its singleton record. Write
$D$ for the defects. Every $q+1$ defects contain a record
of size between two and $q+1$. Every minimal record $R$
supported on $D$ has a witness containing all its endpoints.
Within those endpoints the original bare edges are **exactly**
$R$, and there is no triangle and no template edge.

Here is a general descent test. On a subset $D'$ of defects
draw a graph of incompatible pairs, joining two edges if
their endpoints contain a triangle, a template edge, or a
bare edge **outside $D'$**. Every record contained in $D'$
is an independent set there. Hence any clique of size $q+1$
gives descent by deleting that clique after installing $Q$.
This applies with the outside test recomputed for every
chosen $D'$. More generally any $q+1$-set excluding all
possible records works. For any $r\ge q+1$ defects, every
$q+1$-subset contains at least one pair lying together in
a record supported on the $r$ defects. The graph of such
pairs has independence at most $q$, so for $q>0$ it has
at least $r(r-q)/(2q)$ edges, by the random-order bound
$\alpha\ge r^2/(r+2e)$ (take vertices earlier than all
neighbours and use Cauchy-Schwarz).

**One new contact $uv$.** For any two distinct defects $e,f$
the pair itself must be a record. In particular the endpoints
cannot span any third bare edge, even another defect. Thus
$D$ is a star forest: a path of three edges would contradict
the assertion on the outer two edges, and triangles of bare
edges are impossible. Different stars can still have marked
contacts between them. No two defects together touch both
$u$ and $v$. For $r$ defects there are at least $\binom r2$
distinct simultaneous witnesses. This is stronger than
requiring each defect individually to permit a tie exchange.

A local consequence is that on every three-edge bare path,
one of the two outer erasures has a witness avoiding $uv$.
For any two old bare edges with a third bare edge among
their endpoints, the vertices common to **all** erasure
witnesses of both edges have pairwise distance at most two
in $G$. Otherwise join a distant pair. For a marked edge
the same diameter bound holds for its own common set by §1.

Under the optional tie let $b(x)$ be bare degree. A defect
$xy$ allows replacing $xy$ by $uv$, so
$$
 b(x)+b(y)\ \ge\ b(u)+b(v)+2-|\{x,y\}\cap\{u,v\}| .              \tag{3}
$$
Expand the squares after cancelling the common endpoints.
In particular for a swap at $u$, the displaced endpoint
has strictly larger bare degree than $v$.

### Ramsey templates on the same witnesses

Take $p$ independent labels with disjoint links and any
triangle-free template $Q$ on them of independence number
at most $s$, available when $p\le M(s)$. One may use at
most $\lfloor ps/2\rfloor$ edges since each neighbourhood
is independent. Every marked edge has an erasure witness
using at most $s$ labels. For the bare edges whose every
erasure witness uses more than $s$ labels, the joint test
of §2 applies to **the entire family**, for every such
template. In particular if more than $\lfloor ps/2\rfloor$
such bare edges can be chosen so that every two span a
triangle or an outside bare edge on their endpoints, there
is descent. The outside edge must lie outside the chosen
family. With a rooted template as in
[RootedTemplates §2](RootedTemplates.md), the same argument
replaces the label count by prescribed simultaneous inclusion
and avoidance on the erasure witnesses. Specifically, if
all witnesses of an edge avoiding the root block use more
than $s$ other labels, a witness surviving the template
meets the root block, avoids the prescribed neighbours
and uses at most $s-1$ other labels.

## 3. A common exception set at a pivot

Fix $i$ with bare neighbourhood $B$. Let $Y$ be independent
at distance at least three from $i$, and put $Q=iY$.
Restrict (1) to deletions $iX$ with $X\subseteq B$. There
is an exact formulation using **only original maxima**.
Form a hypergraph on $B$ from
$$
  T\cap B,\qquad
  |T|=c,\quad T\text{ safe in }G,\quad
  T\cap(\{i\}\cup Y)=\varnothing,\quad
  T\cap N(i)\text{ independent}.                                \tag{4}
$$
The traces are nonempty since otherwise $i$ could join.
They are exactly the full records contained in the star
after identifying a spoke with its endpoint. Delete $i$ from
an excess or add it to $T$ to see both directions.

Choose an inclusion-maximal $X$ containing no trace. Then
$|X|\le |Y|$. For **every** $x\in B-X$ there is a distinct
maximum $T_x$ in (4) with
$$
                    x\in T_x\cap B\subseteq X\cup\{x\}.           \tag{5}
$$
The same $X$ works throughout. If $|Y|>0$ and every point of
$B$ has bare degree at most the minimum on $Y$, the optional
tie gives $|X|<|Y|$: at equality the pivot degree is unchanged
and the squared-degree sum strictly increases. The same proof
applies on any restricted subset of low-degree spokes, with
all other spokes kept.

These maxima pay simultaneously for every subset of the
avoided vertices. For any $A\subseteq Y$ let $d(A)$ be the
deficit of a largest original safe set through $A$. Every
transversal in $T_x$ of the bare singleton and selected
triangle-pair blockers of $A$ has size at least
$|A|+d(A)$, since dropping it permits adding $A$. All
blockers lie outside $N[i]$. Choosing a point per blocker
arbitrarily gives, by Hall, distinct representatives for
$Y$ outside $N[i]$ in each $T_x$.

In particular take a vertex $y$ of maximum bare degree and
any $i$ at distance at least three from it. For **every**
incident edge $ix$, bare or marked, there is an original
erasure witness missing $y$. For bare edges use (5) with
$X$ empty and $Y=\{y\}$, adding $i$ back after erasure.
For marks use §1. Dropping either endpoint gives two original
maxima missing $y$, differing by just the endpoint exchange.
More generally for any clean erasure witness avoiding
$Y$ at $ix$, the two maxima share **the very same blockers**
of $Y$, since neither exchanged point touches $Y$. This
applies to every marked spoke for the whole $Y$ without
a degree comparison. For $Y=\{y\}$ without that comparison
every pair of bare endpoints whose single erasures have no
witness avoiding $y$ has an original maximum in (4) whose
bare trace is exactly that pair, by §2.

## 4. Why single-edge criticality is insufficient

Take the cycle on $2k+1$ vertices, $k\ge4$, in cyclic order
starting at zero. Its cap is $k$ and every edge is essential.
Erasing $j(j+1)$ gives an even-length path with unique
maximum of size $k+1$, starting at $j+1$ and taking alternate
vertices through $j$ (indices modulo $2k+1$). Add $04$,
which is bare. The erasures $45$ and $67$ both require
$0,4$ in their unique witnesses. But their endpoints span
$56$ too. Thus deleting both while adding $04$ preserves
the cap bound and saves a bare edge. Each individual
replacement only ties the edge count. This is an unbounded
control, not a proposed maximum-order failure.

Conversely take $r>q\ge1$ disjoint edges plus $2q$ isolates,
of cap $r+2q$. Add a matching on the isolates. Every original
edge is essential and every one is defective. Deleting any
$k$ original edges now gives cap $r+q+k$. Thus (2) is sharp
and the minimal records are **all** $(q+1)$-subsets of the
old matching. When $q=1$ the star forest can accordingly
have arbitrarily many components in the local test. This
example is below maximum order even by disjoint edges.
The number of defects alone cannot certify descent.

[Checks](bare_exchange.py) verify the record formula, simultaneous
witnesses, pivot traces and the cycle exchange. The obstruction
left by (2) is a dense system of joint records on the same
graph. The proof does not force a violating template in every
maximum-order first failure.
