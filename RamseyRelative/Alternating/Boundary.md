# Replacing six boundary vertices by seven

Use [Repair §2](../DegreeThree/Repair.md). Fix either triangle-free side
$H$ of order $N$ and independence at most $C=b+1$. Write
$W=R\cup B$, $P=V(H)\setminus(\{v,p\}\cup W)$, $J=H[P]$.
Then $\alpha(J)\le b$. Write $\mathcal M,\mathcal L$ for the independent
$b$-sets and $(b-1)$-sets of $J$. Use the same exterior vertex set $P$
for the second sign, with its own edges and families. Success on one
sign gains one vertex. No new contact is required to be an edge of
the host.

## 1. An explicit replacement using just two ranks

Let $X,Y,Z,T$ be disjoint subsets of $P$ with
$X\cup Y\cup Z$ and $Y\cup T$ independent in $J$.
The following conditions suffice.

* Each member of $\mathcal M$ meets all three of $X,Z,Y\cup T$.
* Each member of $\mathcal L$ meets $X\cup Y$ or meets both $Z$ and $T$.

Keep $J$ and add a graph $D$ on $0,\dots,6$ with edges
$$
              03,05,14,15,25,26,36,46 .
$$
Attach each old vertex in the indicated class to these sites of $D$.

| Class | Sites |
| --- | --- |
| $X$ | $1,2,3$ |
| $Y$ | $0,2,4$ |
| $Z$ | $3,4,5$ |
| $T$ | $0$ |

All other exterior vertices have no new neighbours. Every row of
the table is independent in $D$, every column has independent
contacts in $J$, and $D$ is triangle-free. For example $D$ is
a five-cycle $0,3,6,2,5$ with a second path $5,1,4,6$.
The two conditions are **exact** for this construction.

To see this, fix an independent exterior set $I$. Its available sites
are those left after deleting the rows it meets. The inclusion-minimal
patterns of rows met that force a given upper bound on the remaining
independence number are as follows. Juxtaposition denotes meeting
every listed row.

| Bound | Minimal patterns |
| --- | --- |
| 3 | empty |
| 2 | $X$, $Y$, $ZT$ |
| 1 | $XYZ$, $XZT$ |

For the first line a five-cycle contributes at most two and
the edge $14$ at most one. For the second, deleting $X$ leaves
the path $0,5$ and the edge $46$, deleting $Y$ leaves $15,36$,
and deleting $ZT$ leaves $1,2,6$ with edge $26$.
Deleting just $Z$ or just $T$ leaves an independent triple.
For the last line both displayed patterns leave only $6$.
Missing $X$ leaves $1,6$ independent, missing $Z$ leaves $5,6$,
and missing both $Y,T$ leaves $0,6$. This proves the table.
Hence all $|I|\le b-2$ are automatic and the other two sizes
give precisely the tests above.

One can use this rule simultaneously by requiring independence in
the union of the two exterior graphs and testing the unions of the
respective trace families. This stronger sufficient test uses exactly
the same new edges on both signs.

## 2. A necessary support condition for arbitrary replacements

Call $A\subseteq P$ the allowed set of contacts. Suppose
$\alpha(J-A)\ge b-2$. For each $u\in A$ call it forced if
$I\cap A=\{u\}$ for some $I\in\mathcal L$.
Any triangle-free replacement by seven vertices preserving $J$
and the cap, with all exterior contacts in $A$, requires **two
independent subsets of the unforced part of $A$ whose union hits
every member of $\mathcal M$**. They may overlap. In particular,
one maximum all of whose possible contacts are forced rules out
every such replacement.

Here is the small graph fact behind this restriction.

**Lemma.** In any triangle-free seven-vertex graph $D$ with
$\alpha(D)\le3$, there exist two nonadjacent vertices belonging
to no independent transversal of its independent triples.

**Proof.** Every degree-three vertex lies outside every such
transversal, since its entire neighbourhood is an independent
triple. Degrees are at most three, so it suffices to consider a
clique of at most two degree-three vertices.

* If there are two, say adjacent $x,y$, let $R',B'$ be their
  respective other neighbours and $z$ the last vertex. The two
  pairs are disjoint. To prevent an independent four-set with
  $x$ or $y$, $z$ must meet each pair. It therefore has exactly
  one neighbour in each. Those two neighbours have used both
  edges. The other members of $R',B'$ must be adjacent to avoid
  an independent four-set on $R'\cup B'$. A transversal containing
  $z$ would have to take both these adjacent vertices to meet
  the triples at $x,y$. Hence $x,z$ work.
* If $x$ alone has degree three, let $U=N_D(x)$ and
  $Q=V(D)\setminus(U\cup\{x\})$. Every vertex of $Q$ meets $U$
  since $U$ is an independent triple. Each vertex of $U$ has room
  for just one more edge, so the edges across are a perfect
  matching. The graph on $Q$ has maximum degree at most one and
  must contain an edge because $x$ misses $Q$. Write this edge
  as $ab$ and the remaining vertex as $c$. Hitting $xac$ and
  $xbc$ without $x$ forces $c$ or both $a,b$. The latter is
  impossible. To exclude $a,b$ as well, note that if a transversal
  takes $a$, it must miss the mate of $a$ in $U$ and must miss
  $b$. The triple formed by $b$ and the mates of $a,c$ in $U$
  is then missed since $c$ was taken. The same holds for $b$.
  Thus $x,a$ work.
* For maximum degree at most two there must be an odd cycle
  since a bipartite graph of order seven has an independent
  four-set. The possibilities are a seven-cycle or a five-cycle
  and an edge. In a seven-cycle removing at most two vertices
  leaves an independent triple, and removing an independent
  triple leaves four vertices with one edge. In the other graph
  one endpoint of the edge survives and so does an independent
  pair on the cycle. There is no such transversal in either graph.

For the application let $D$ be the new induced graph. An independent
$(b-2)$-set in $J-A$ forces $\alpha(D)\le3$. For any forced $u$ its
neighbours in $D$ are independent and must hit every independent
triple there. A missed triple would extend the defining near trace
past $C$. Take the two sites supplied by the lemma. Their exterior
neighbourhoods are independent and contain only unforced vertices.
A maximum missing both could take the two sites together, as claimed.

## 3. Sharpness on the common example

Take [the small part with diagonals](Example.md) and let $A$ be the
four guards $U$. Both signs have the same exterior, with maximum
$U$ and $\alpha(J-U)=2=b-2$. Each guard is forced. For instance
$g_{r_0},a_{10},a_{11}$ is an independent triple, and exchanging
indices and shores yields the other three. By §2 no seven-vertex
replacement using only guards can succeed, even if every edge of
the original boundary is discarded.

**One additional edge suffices.** Apply §1 with
$$
 X=\{g_{r_0},g_{s_0}\},\quad Y=\{g_{r_1}\},\quad
 Z=\{g_{s_1}\},\quad T=\{a_{00}\}.
$$
The unique maximum meets $X,Y,Z$. Every triple missing $X\cup Y$
must contain $g_{s_1}$ and two nonadjacent $a$ vertices missing
that guard, necessarily $a_{00},a_{10}$. Thus both signs admit
the very same replacement. The only contact outside $U$ is
$0a_{00}$.

The same sharp statement holds for the enlarged construction
in [Example.md](Example.md), after any live route and on either
sign. The exterior outside this small part has rank at most $b-4$
by summing the bare block and circulant bounds. A common independent
set of size $b-4$ with no contacts to the small exterior is given
by all right shores and the specified circulant sets. Thus the
maximum, four forcing triples and the independent pair outside
$U$ lift by $b-4$ vertices for §2. Conversely every maximum
restricts to a small maximum and every near trace restricts to
a small maximum or triple. The §1 patterns still pass and the
same single extra contact suffices. This gains one vertex for
arbitrary debt on that family.

## 4. A smaller change, freeing the old bare neighbour

Put $K=H[P\cup W]$, $A_w=N_H(w)\cap P$ and $E=N_H(p)\cap P$.
For each nonedge $rs$ of $H$ across $R,B$ take all members of
$\mathcal L$ avoiding $A_r\cup A_s$. Call their combined family
$\mathcal Q$. Precisely the independent $C$-sets of $K$ arise by
adding such a pair to the corresponding trace. Indeed every row
meets every maximum, two vertices from one shore can gain $v$
safely, and the matching on $W$ permits at most two vertices.
In particular $E$ hits $\mathcal Q$ since otherwise $p$ could join.

Replace $v,p$ by a path $x,y,z$ and keep $K$. Attach $x,z$ to
$R\cup L_R,B\cup L_B$ respectively. Here $L_R,L_B$ are independent
in $J$ and avoid the rows of their respective shores. Attach $y$
to any independent $Y_0\subseteq P$ disjoint from $L_R\cup L_B$.
The result is triangle-free and preserves the cap precisely when

* $L_R\cup L_B$ hits $\mathcal M$, and
* $Y_0$ hits $\mathcal Q$.

In fact $x$ and $z$ individually hit all $C$-sets of $K$ through
their shores. For $y$ alone the second test is exact, and for
$x,z$ together only the exterior remains, giving the first test.
Taking $Y_0=E$ gives the old supplement test. If only deletion
of contacts at $p$ is allowed, the largest possible choice is
$E\setminus(L_R\cup L_B)$. Thus every $I\in\mathcal Q$ forbids
swallowing its entire nonempty set $I\cap E$ with the supplements.

There is a second path variant dropping $p$ entirely. Attach both
ends to $R$ and the middle to $B$. In addition give the ends
independent supplements $L_1,L_2$ avoiding the rows of $R$.
The three singletons still hit all $C$-sets of $K$. The double
now requires that $L_1\cup L_2$ hit every independent $b$-set
in $H[P\cup B]$. This includes exterior traces of sizes
$b,b-1,b-2$ according to the number of vertices used from $B$.
The criterion is equivalent to finding an induced bipartite
subset of $P\setminus N_H(R)$ meeting those sets. Use its two
colour classes as supplements, or remove any overlap from one
supplement for the converse. The shores can be interchanged.

## 5. Controls

Run `python3 -B RamseyRelative/Alternating/boundary.py` from the
repository root. [The script](boundary.py) checks all 16 patterns
in §1 and all 13,842 labelled triangle-free graphs on seven vertices
of rank at most three in §2. The union of all independent triple
transversals has size $0,3,4,5$ in respectively $5022,5040,2520,1260$
graphs. It checks §3 directly and enumerates the path choices of §4
on both small parts and signs.

| Diagonals | End pairs allowing trimmed $E$ per sign | Triples with free middle per sign | Common end pairs with sign-specific free middles |
| --- | ---: | ---: | ---: |
| Present | 15 | 27 | 0 |
| Absent | 17 | 62 | 4 |

In each case just one deletion from $E$ suffices on either sign.
There is no common choice with trimmed $E$, nor any common triple
including a free middle. The second path variant fails on both
parts for both signs and both shores. These are tests of specific
constructions. They do not decide whether some replacement always
succeeds on at least one sign.
