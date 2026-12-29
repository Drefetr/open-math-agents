# 40 · Splitting a root and paying for the lost labels

**Partial bridge, on paper.** Write $M(C)=M_3(C)$. For a finite simple
K₄-free graph $G$ of safe cap $C$, fix $r$ such that $F=G-r$ has a
good signing with the ambient marks. Put $N=|F|$. The target is a
triangle-free graph of order $N+1$ and independence at most $C$.
The general case remains open.

* **One lost label.** If $r$ has no bare neighbours and deleting
  one point makes its link bipartite, the comparison holds. Only the
  link induced by the endpoints of certain **blocked** edges actually
  needs to be bipartite. This can be tested for every signing, on
  either side, even using a fresh signing after the additional
  deletion. In particular a bare count plus opposite-link cover cost
  of at most **three** always suffices (§§2–3).
* **Arbitrary loss.** One can delete a whole set containing all the
  bare neighbours and still use that bipartition. A tree on the
  deleted labels pays back all but one of them if its edges have
  compatible neighbourhoods. A more general version allows conflicts
  among the deleted labels (§4). A second construction keeps arbitrarily
  many bare neighbours even when no such tree is supplied (§5).
* **Private triangles.** At full order, if a side has a degree-two
  vertex $x$ with marked edge $xy$ and just one private triangle
  $xyz$ for $xy$, then there are **four pairwise vertex-disjoint
  marked hits with multiple private triangles**, two paid privately
  at $y$ and two at $z$. Both $y,z$ have at least 14 host neighbours.
  Thus in the one-private case every degree-two vertex on that side
  is incident only with bare edges (§7). A separate propagation rule
  works without a low degree or removable clause (§6).

The first two constructions are direct. The degree-two conclusion
uses the order obstruction, including uniqueness of smaller completions.
No consecutive gap of four is assumed.

## 1. Induction, sides and allowed changes

A safe set contains no ambient bare edge and no triangle. In any
induced subgraph, intrinsically safe implies ambient-safe. Every
ambient bare edge that survives is still bare, while an old marked
edge can become bare when its last triangle disappears. The reverse
implication need not hold.

The class with **at most** one deletion to a good signing is hereditary.
Restrict the signing off $r$, deleting $r$ first only if still present.
Every surviving triangle retains all three marks and both signs. Forget
signs on newly bare edges when using intrinsic markings. Conversely,
an intrinsic signing off a root extends to the ambient marked restriction
by assigning the extra signs arbitrarily, since no surviving triangle
uses those extra edges. These steps do not change a walk's frozen
markings. All tests here on $F$ and its subsets use the marks
of $G$ unless a new host is explicitly formed.

Thus one may take a first failing cap within this class. At $C=0$
only the empty graph qualifies. At a positive cap one may restrict a
failure to $M(C)+1$ labels, retaining $r$ and recomputing markings in
the resulting host. In fact $N\le M(C)$ already by the side argument
below, so every failure has $N=M(C)$. Smaller-cap induction supplies
order and cap alone. The constructions need no additional inherited
information from induction.

Call a graph $K$ on $F$ admissible if it is a triangle-free subgraph
of $G[F]$ containing all ambient bare edges there and hitting every
triangle of $F$. Colour the retained marked edges red and the omitted
ones blue. This gives exactly the oriented good signings, since every
triangle has one or two red edges. The opposite side keeps the bare
edges and the blue edges. Every independent set on either side is
ambient-safe. Use the same definition on any smaller old set.

At full order **every** triangle-free graph on $N$ labels of cap $C$
has independence $C$ and is blocked. Every independent row misses an
independent $C$-set, or a new vertex on that row works. It is connected
as well. Otherwise take anchors in distinct components, join their
open neighbourhoods completely and add a vertex adjacent to the two
anchors. There is no triangle, and an independent set using the new
vertex can replace it by one anchor in the original graph. See
[Gluing §1](../../Gluing.md). All these tests apply again after each
cap-preserving change of a whole side, even outside the host. Ambient
safety needs its own justification after a change.

Minimise the number of retained marked hits, first by stripping
dispensable hits inside a side, then, when specified, globally over
all signings and both orientations. Every hit $e$ left after inclusion
minimisation has a **private** triangle, one with $e$ as its only
retained edge. The two other edges are blue **now**. Relative to the
initial side either both were opposite, or one was opposite and one
was stripped. Two stripped legs would have given an initial retained
triangle. Global minimisation need not be achievable by stripping a
particular side.

A hit critical for independence, meaning its removal raises $\alpha$
from $C$, is private somewhere. A new independent $(C+1)$-set must
contain a host triangle, and every such triangle in it was private
for that hit. The converse is not used. A further trimming for
independence alone can lose the ambient-safety property.

One may also minimise the number of marked edges of the **host** at a
fixed failing order and cap. Deleting any marked edge preserves the
class, by restricting the signing and recomputing marks. It must raise
the safe cap. In a newly safe $(C+1)$-set every former triangle used
the deleted edge, and the other two legs of each such triangle still
lie in triangles after deletion, or they would now be bare in the set.
Such a former triangle exists since old bare edges were preserved.
So every marked edge has a triangle whose other legs both have at
least two supports. This is a different necessity from either form
of side minimality. Adding a nonedge with no common neighbour adds
only a bare edge and preserves the class and cap bound. Arbitrary
rewirings below are comparisons with their own independence proofs.

## 2. Which link edges actually need two rows?

Let $B$ be the bare neighbours of $r$, $W$ its marked neighbours and
$L=G[W]$. The link is triangle-free, and $B$ is independent and
anticomplete to $W$ in the host. A row is a neighbourhood on the indicated
old set. A top means an independent set of the current cap. In any
admissible graph a $C$-top missing $B$
must contain an omitted edge of $L$, or it could take $r$ safely.

Delete an old set $D\supseteq B$, put $P=F-D$ and take any admissible
$J_0$ on $P$. Complete it by adding **every** omitted link edge on $P$
whose endpoints have no common $J_0$-neighbour. Write $J$ for the
result. A host triangle cannot contain two link edges since it would
lie in $N_G(r)$. Thus all additions work simultaneously and create no
new obstruction to another link addition. Any common neighbour
blocking an omitted link edge lies outside the link, and the two
legs are marked. Equivalently these blockers are exactly its private
centres in the opposite side on $P$.

Let $E$ consist of the remaining omitted link edges and $U$ of their
endpoints. Then

$$
 G[U]\text{ is bipartite}
 \quad\Longleftrightarrow\quad
 \text{two disjoint independent rows of }J
 \text{ each cover every edge in }E.                         \tag{1}
$$

Indeed each such edge must have one end in each row. Every retained
edge between endpoints must also cross. Conversely take the two
shores of a bipartition, allowing empties. The equivalence concerns
these edge covers. Other top transversals are possible.

If $|D|=1$, put two adjacent new vertices on those rows. The result
is triangle-free. A set taking one new vertex misses one row, hence
its old part is ambient-safe and has no root-link edge. It can take
$r$ in the host. This proves the cap and gives $N+1$ vertices.
In particular, when $B$ is empty, it suffices that $L$ become
bipartite upon deleting one vertex. If $L$ is already bipartite,
assign opposite spoke signs across it and keep $F$ as signed.

Here is the obstruction written directly in terms of private hits.
Start with an admissible $K$ on $F$, use its **opposite** for $J_0$
after restricting to $P$, and for a red link edge $e$ let $Z_e$ be
its private centres in $K$. Then

$$
 U=\bigcup\{ e:e\text{ red in }L,\ e\cap D=\varnothing,\
                         Z_e\setminus D\ne\varnothing\}.      \tag{2}
$$

Edges in this union are viewed as two-element sets. In particular
deleting one private centre can clear many link edges at once.
For $B=\varnothing$ a failure requires an odd cycle on these
endpoints after **every** single deletion, for **every** $K$.
When each red hit is private exactly once, deleting $s$ removes the
whole class centred at $s$ as well as the edges incident to $s$.
The odd cycle may use edges of both colours. Looking only for an
odd cycle of one sign would overstate the obstruction.

There is an internal version. For $u\in F$ with no ambient bare
contact in $F$, take $G[F]$ as a restriction with frozen marks and
split $u$ into two adjacent vertices, using (1) on $F-u$ for the
link of $u$. This already gains one over $N$. In a failure both
colour endpoint sets must therefore induce nonbipartite links,
even before completing. If every red hit is private exactly once,
the endpoints of the blue edges of this link lie among the red
neighbours of $u$ and the unique private centres for their spokes.
Indeed each blue rim has a red spoke, and if it has only one it
certifies that spoke's private centre. The union has size at most
$2\deg_K(u)$ and must contain an odd cycle of length at least five.

## 3. A cover of cost three

Fix $K$ and cover all blue link edges by $A\subseteq W$. Define
$d=|B|+|A|$. If $A$ is $K$-independent, $B\cup A$ is an independent
top transversal, so one new vertex suffices. If $A$ contains a red
edge $xy$ and $|A|=2$, replace $x$ by all its blue link neighbours.
They are independent and none sees $y$ by triangle-freeness of $L$.
This gives the previous case.

**For $d\le3$ the comparison always holds.** The only outstanding
case has $B=\varnothing$ and $A=\{x,y,z\}$ with $xy$ red. Delete
$z$. Every remaining blue link edge touches $x$ or $y$. Its endpoints
lie in $N_L(x)\cup N_L(y)$, a union of two disjoint independent sets
since $xy$ is a link edge. Equation (1) applies even without completing
the link. The order bound is unconditional and uses no minimality.

More generally, keep $xy$ red inside $A$ at any cost $d$ and put
$T=K-(A\cup B)$. Then $\alpha(T)\le C-1$ by adjoining $r$.
For $i=x,y$ let $R_i$ be its $K$-row on $T$ and $P_i$ its blue link
neighbours there. Each $R_i\cup P_i$ hits all
$(C-1)$-tops of $T$, since a miss can take $i,r$ safely. Each union
is bipartite, and the two unions are disjoint. A common $R$-contact
makes a retained triangle, and a common contact involving a $P$-row
makes a K₄ with $r,x,y$. A four-cycle with opposite rows $R_x,P_x$
and $R_y,P_y$ therefore adds four at cap $C$. An independent opposite
pair loses a top, and taking only one site already fits. This is the
same payment at $d=3$ and explains why further labels are needed for
larger $d$.

## 4. Paying back a larger deletion set

Here is a way to make (1) useful with many bare neighbours or many
odd cycles. Choose **any** admissible $K$ on $F$. Take nonempty
$D\supseteq B$ and $P=F-D$. Use $J=K[P]$ or its link completion in
§2. More generally $J$ may be any triangle-free supergraph of $K[P]$
inside $G[P]$. Suppose (1) holds for the omitted link edges of $J$.

**Tree version.** Suppose $D$ is $K$-independent. On $D$ join $a,b$
when
$$
             (N_K(a)\cup N_K(b))\cap P
               \quad\text{is independent in }J.             \tag{3}
$$
If this auxiliary graph is connected, the full comparison holds.
Use two adjacent sites as in §2 and, for each edge of a spanning
tree, one further site with row (3). These further sites see no
other sites. This is triangle-free and adds $2+|D|-1$ to $|P|$.

If no tree site is selected, the §2 proof works. If $j>0$ tree sites
are selected then their endpoints number at least $j+1$, by acyclicity.
All those endpoints can be appended to the old part in **the original
$K$**. This pays for the tree sites and whichever one of the two
adjacent sites was taken. Nothing requires the endpoints to be safe
together with $r$.

For example, when $K[A]$ consists of a single edge $xy$ and isolated
vertices, take $D=(A-\{x,y\})\cup B$. Unless the root already extends
by §3, $D$ is nonempty. With $J=K[P]$, (1) holds by the two
neighbourhoods of $x,y$ in $L$. In (3) the only obstruction is a
three-edge path from $a$ to $b$ in $K$ through $P$. Hence failure
requires a nontrivial cut of $D$ **every cross pair of which has
such a path**. This applies at any cost, including a removable
clause with an assignment satisfying all other clauses. It requires
only the indicated cover, with no claim that every instance has one.

**Conflict version.** The following more flexible condition replaces
(3). Choose a triangle-free graph $H$ on $|D|-1$ sites and subsets
$D_i\subseteq D$ for its sites. Use rows
$R_i=P\cap\bigcup_{v\in D_i}N_K(v)$, independent in $J$ and disjoint
along edges of $H$. For every nonempty independent $I$ of $H$ require
$$
    \bigcup_{i\in I}D_i\text{ independent in }K,\qquad
    \left|\bigcup_{i\in I}D_i\right|\ge |I|+1.                \tag{4}
$$
Install $H$ with these rows and no edges to the two adjacent sites.
Precisely the same replacement proves the cap. For a simple sufficient
implementation take the $D_i$ to be tree edges, each a $K$-nonedge.
Join two tree sites whenever any $K$-edge runs between their pairs.
Then (4) follows automatically, leaving triangle-freeness of $H$ and
the two row conditions to check. This version allows $K[D]$ to
contain edges. Neither proof infers safety from an arbitrary edited
graph.

## 5. Two nonadjacent sites, retaining the bare contacts

There is another option when the bare set is large. Delete just
$t\in F-B$ and use **any** admissible $J$ on $P=F-t$. Use two
independent rows $U,V$ in $J$, now allowed to overlap, each containing
$B$ and covering every omitted link edge of $r$ on $P$. Take a
label $s\in W$, possibly $t$. Suppose
$$
 \begin{split}
 (N_G(r)\cap N_G(s)\cap P)&\subseteq U\cup V,\\
 \{p\in P:sp\text{ bare}\}&\subseteq U\cup V,
 \end{split}                                                 \tag{5}
$$
and $U\cup V$ covers every edge of $G[N_G(s)\cap P]$ omitted by $J$.
If $s\in P$, require $s\in U\cup V$ too.

Add two nonadjacent sites on the rows. A set using just one can
replace it by $r$. A set using both has an old part avoiding $s$,
safe with $r$ and also with $s$ by the second line and the cover at
$s$. The pair $rs$ is marked. The first line excludes the only
remaining triangles. So the old part can take both $r,s$ in $G$.
Again the order is $N+1$.

For a concrete sufficient condition take $t\in W$ with $L-t$
bipartite. Begin with $B$ and one whole shore on each row. Choose
any $s\in W$ and take $J=K[P]$. If every point of
$$
                  N_K(s)\setminus(B\cup W)
$$
has no $K$-neighbour in $B$ and misses at least one shore in $K$,
distribute these points to shores they miss. They are mutually
independent. Now (5) and the cover at $s$ hold, since every omitted
rim at $s$ has at least one retained spoke. In particular this
works with arbitrarily many bare contacts and with no connectivity
test on them. One may choose the bipartition component by component.

More exactly, for fixed $J$ and any independent rows the two
nonadjacent sites work iff both rows hit all $C$-tops of $J$ and
their union hits every independent $(C-1)$-set of $J$. This follows
by separating the three nonempty choices of sites. Thus for the
initial two shores above a failure already supplies a $(C-1)$-set
off $N_G(r)$, and every such $K$-independent set must have a
$K$-neighbour of **each** $s\in W$, by the same $r,s$ insertion.
An abstract extremal input alone supplies no such simultaneous link
condition.

## 6. Changing private hits and rechecking the root

Here are restrictions that do not assume a removable clause. Always
recompute common neighbours, private triangles and the root-link
clauses on the current signing. For a single red $e$ with unique
private triangle, transferring the hit to one blue leg $f$ and
dropping $e$ works exactly when the ends of $f$ have no common
neighbour in $K-e$. This checks triangle-freeness and the only
potentially missed triangle. If a blue $f$ can be added even to
$K$, simultaneously drop all red edges whose sole private triangle
uses $f$. No two drops lie in a triangle. Those at the same endpoint
of $f$ go to distinct common neighbours of its ends, independent by
K₄-freeness. Those at opposite ends either are disjoint or would
contradict addability. Thus the transfer works, so global minimum
red count permits at most one such drop per addable $f$.

A related fact used after a deletion is that in $K-w$ one may drop
**all** red edges whose sole private centre is $w$. Two such edges
in a triangle would put a triangle in $N_G(w)$. No triangle surviving
the deletion loses its last hit. This argument does not extend
automatically to different centres.

### An obstruction at every unpaid red clause

Choose a signing minimising the red count, then among all such
signings and root assignments choose $A\subseteq W$ covering the blue
link edges with as few red edges inside $A$ as possible. This is a
finite choice since $A=W$ is allowed. Interpret $A$ as the red spokes.
Assume a failure, so some red $uv$ lies in $A$. Suppose every
retained marked edge in this chosen signing has exactly one private
triangle. Let $w$ be the private centre of $uv$. Then $w$ does not
see $r$ by K₄-freeness.

In the link $G[N_G(w)\cap F]$ write $X,Y$ for the red and blue
spokes, identifying a spoke with its far endpoint. All are marked
except possible isolated bare spokes, which we omit. Inside $X$
all edges are blue, inside $Y$ all are red. Direct cross edges
from $X$ to $Y$ for blue, from $Y$ to $X$ for red. Each $X$-vertex
has exactly one outgoing arc, by the private triangle of its spoke.

**From each of $u,v\in Y$, the set reached by directed paths
(including the seed) must contain both ends of an edge inside $X$.**
In particular even after discarding all $Y$-internal edges the
undirected component of either seed contains an odd cycle.

To prove this take the reached set $Q$ from one seed. Suppose
$X\cap Q$ has no internal edge. Flip exactly the spokes to $Q$ and
drop from red every internal $Y$-edge with at least one end in $Q$.
For mixed edges, closure under the directed arcs prevents a
monochromatic triangle at $w$. For $X$-internal edges this is the
independence assumption. Each dropped $Y$-edge now has a red spoke
at $w$ and every undropped one still has two blue spokes. Away from
$w$ none of the drops can create a missed triangle, by the
single-centre argument above. No new all-red triangle is possible
away from $w$.

At least $uv$ was dropped. Every reached $Y$-vertex except the seed
has an incoming arc from a reached $X$-vertex, so
$|Q\cap Y|\le1+|Q\cap X|$. The red count cannot increase. Minimality
forces equality and **just one** drop. The spokes at $w$ are off the
root link, so its only change is that $uv$ turns blue. The same $A$
covers it, and one fewer red conflict remains, a contradiction.
The odd cycle follows from the even path between two reached
$X$-vertices in the cross graph and the edge between them.

This is a necessary condition at the stated optimum. One cannot
assume the singleton property persists under the optimisation.
If only the chosen $uv$ has a unique centre, the following weaker
switch still works. Require the reached $X$ part independent and
no internal edge of the reached $Y$ part except possibly $uv$.
Flip the reached spokes and drop **only** $uv$. The same triangle
checks work. This improves the root conflict count if one minimises
that count first, without requiring minimum red count. For multiple
private centres of $uv$ one may perform this latter switch at all
of them simultaneously if each passes, with the seed chosen
separately. They are host-independent by K₄-freeness, hence no
triangle uses two centres. All private triangles of $uv$ are
rechecked, and $uv$ is still the only change in the link of $r$.

## 7. A single private triangle at a degree-two vertex

**Theorem.** Suppose $N=M(C)$ and let $K$ be any admissible graph
on $F$. Suppose $N_K(x)=\{y,q\}$, $xy$ is marked and its unique
private triangle is $xyz$. No hypothesis is made on the other hits.
Then $K$ has a matching of four marked edges disjoint from
$\{x,y,q,z\}$, each with at least two private triangles. Two have
private centre $y$ and two have private centre $z$. Also
$\deg_G(y),\deg_G(z)\ge14$.

In particular if every retained marked hit has exactly one private
triangle, a degree-two vertex has only bare incident edges in $K$.
If some cap-preserving removal of an edge at a degree-three vertex
produces an admissible side, the same theorem applies there with
private triangles counted afresh.

### 7.1. Rigidity at three lost vertices

Put $b=C-1$. In this application $C\ge3$, since $x$ sees $y,q,z$
and a host neighbourhood is safe. Recall
[Critical §2](../../Folding/Critical.md). Any triangle-free graph
$T$ of order $N-3$ and cap $b$ has all of the following properties.

1. Its independence is $b$. Otherwise two disjoint additional edges
   would give order $N+1$ at cap $C$.
2. It cannot have two disjoint bipartite sets each meeting all
   $b$-tops. Otherwise attach a four-cycle as in §3 using the two
   bipartitions on opposite pairs.
3. Every edge is critical for independence, and every nonedge has a
   common neighbour. Indeed two points at distance at least three
   have disjoint bipartite closed neighbourhoods hitting all maxima.
   Erasing a noncritical edge would also give this situation in the
   resulting capped graph.
4. Fixing $T-h$ determines the row $P=N_T(h)$ uniquely among
   triangle-free completions of cap $b$. A proper subset is excluded
   by criticality. For another independent hitting row $A$ with
   $a\in A-P$, use the two sets
   $$
      N_T[a],\qquad
      \{h\}\cup(A-\{a\})\cup(P-N_T(a)).
   $$
   They are disjoint. The second splits into
   $\{h\}\cup(A-(P\cup\{a\}))$ and $P-N_T(a)$. A top missing $h$
   must meet both $A,P$. If its only hit in $A$ is $a$, its hit in
   $P$ avoids $N_T(a)$. This contradicts part 2.

### 7.2. Two completions and their private centres

Write $J=K-\{x,y,q,z\}$ and $T_h=K[V(J)\cup\{h\}]$ for $h=y,z$.
Both have cap $b$. For $T_z$ append $x$ in $K$. For $T_y$ append
$x$ in the host. The only possible retained conflict is the marked
edge $xy$, whose only private centre $z$ is absent. This is where
the singleton hypothesis enters. By uniqueness,
$$
                   P=N_{T_y}(y)=N_{T_z}(z).
$$
The set $P\cup\{x\}$ is host-independent, as all its vertices
see both ends of the host edge $yz$. All edges $hp$ with
$h\in\{y,z\}$ and $p\in P$ are marked.

For $D\subseteq P$ let $F_h(D)$ consist of points $a$ in $J$ such
that $ha,pa$ are both blue for some $p\in D$. Put $F_h=F_h(P)$.
These are private centres for $hp$. They lie outside $P$, and
$F_y,F_z$ are disjoint. Indeed a point seeing both $y,z$ and one
$p\in P$ would give a K₄.

Every $p\in P$ has such a centre for **each** $h$. In $T_h$ erase
$hp$ and take a new independent $(b+1)$-set by criticality. It
contains $h,p$. Adjoin $x$. The resulting $(C+1)$-set has no bare
edge, and its only retained edges are $hp$ and possibly $xy$
(only when $h=y$). A triangle cannot use both since $xp$ is
absent, and the private triangle of $xy$ is unavailable. A triangle
is necessary by the cap, so it is private for $hp$ with centre in
$J$. In particular both $F_h$ are nonempty, since $P$ cannot be
empty by part 3 of §7.1 and $|T_h|\ge b\ge2$.

More generally, any $b$-top of $T_h$ missing $h$ and $P-D$
meets $F_h(D)$. Append $x,h$ to it. The previous argument applies
with possibly several retained edges $hp$, $p\in D$. Two of these
cannot contribute to the same triangle because $P$ is independent
**in the host**. This last check matters for a triangle with two
retained spokes and a blue rim.

### 7.3. A matching and a degree bound

Fix $w\in F_h$ and put $D=N_K(w)\cap P$. No point of $F_h(D)$
equals or sees $w$ in $G$. For its witnessing $p\in D$, the edges
to $p$ have different signs, and adjacency to $w$ would give a K₄
with $h,p$. Consequently, if $F_h(D)$ were $K$-independent, then
$$
               N_{T_h}[w],\qquad
               \{h\}\cup(P-D)\cup F_h(D)
$$
would be disjoint bipartite transversals. For the second, put $h$
with $F_h(D)$, and use §7.2 to see that it hits every top.
This contradicts §7.1. So $F_h(D)$ contains a retained edge and
$|D|\ge2$, since all common neighbours of a single $hp$ are
host-independent.

In particular $K[F_h]$ has an edge $uv$, and applying this conclusion
at $u$ gives an edge avoiding both $u,v$. Every edge $e$ of $K[F_h]$
has private centre $h$. It has another one as well. In $T_g$ for
the other $g\in\{y,z\}$ erase $e$ and take a critical witness of
size $b+1$. Append $x$. The only retained edges are $e$ and
possibly $xy$, which are disjoint. If $xy$ occurs then $z$ is
absent. Thus a required triangle is private for $e$, with centre
different from $h$ since $h$ is absent. This proves the asserted
four-edge matching.

Finally put $k=|P|$, $s=|F_h|$ for either choice of $h$.
Every active point in $F_h$ has at least two retained and at least
one blue contact in $P$. Along a retained edge in $F_h$ the two
host contact sets in $P$ are disjoint by K₄-freeness with $h$.
Hence $k\ge6$ and $s\ge4$. In fact $k+s\ge12$.

* At $k=7$ each matched pair has at most three blue contacts in
  total. If $s=4$, two pairs cannot supply the blue contacts to
  all seven points required in §7.2.
* At $k=6$ each endpoint of any retained edge in $F_h$ has only
  one blue contact in $P$. For such an edge $uv$, apply the
  argument above at $u$ and $v$ separately. The two resulting
  edges both avoid $u,v$. They cannot share an endpoint because
  its unique blue contact would have to lie in both disjoint
  retained contact sets. Thus $s\ge6$.
* At $k\ge8$ the matching suffices.

Counting $P,F_h,x$ and the other point of $\{y,z\}$ gives at least
14 neighbours of $h$. This proves the theorem.

## 8. Two families separating the tests

Both are paper constructions. Use the marked core of
[31 §2](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md).
The only seed properties needed are K₄-freeness, noncolourability,
colourability off $r$, and a link consisting of two pentagons
sharing just the point $o$, with no bare spokes. Recall the
construction. Cone off the two pentagons with $r$. Use separate
distant senders from [Forced §1](../../DegreeThree/Forced.md)
to fix the rim colours, relative to one fresh edge, as 01010
and 10101 starting at $o$. They extend off $r$. Private interiors
and separation of the signals introduce no cross triangles or K₄.
One value of the spoke at $o$ propagates around the first cycle to
a contradiction, the other does so on the second. Remove edges in
no triangle. In particular the link becomes bipartite on removing
$o$.

### 8.1. Exact unbounded deletion cost for (1), paid by the tree

For any integers $q,m\ge1$ and $a\ge0$ use $q$ copies of the core
sharing only $r$. Add $a$ bare neighbours of $r$ with no other
initial contacts. For each point $v$ so far except $r$, add a
private independent group $H_v$ of size $m$ joined to $v$.
Add an independent group of size $m$ joined to every $H_v$.
These extra edges are all bare. Both sides of every signing off
$r$ stay connected after any fewer than $m$ vertex deletions,
since all groups survive and the bare edges alone suffice.

Consider the least $|D|$ with $B\subseteq D\subseteq F$ such that
(1) passes for **some** admissible graph on $F-D$. It is exactly
$a+q$. Every core must lose a point. Otherwise on the intact core
one row alone is independent and covers the omitted link edges.
Give the root spokes to that row the retained sign and all remaining
spokes the other sign. This splits every triangle and contradicts
the seed. This lower bound allows a completely fresh signing after
the deletions.

For attainment take $D=B\cup\{o_1,\ldots,o_q\}$. The remaining link
is bipartite. In any original $K$, $D$ is independent. For distinct
members their rows into $F-D$ have independent union. The only
nonprivate contacts of an $o_i$ there are within its own copy and
no member has a contact in the common group. Thus the auxiliary
graph (3) before any optional completion is complete. The tree
comparison pays the whole debt at the actual safe cap. For $q>1$
there is no globally removable single root clause, since another
intact core remains.

This separation need not have bounded order divided by cap. To see
this, take a connected triangle-free graph $R$ with order divided
by independence as large as desired. Here is an elementary existence
argument. On $n$ vertices with independent edge probability $n^{-3/4}$,
the expected number of triangles is at most $n^{3/4}/6$, while
for fixed $0<\epsilon<1$ the expected number of independent
$t=\lceil\epsilon n\rceil$ sets is at most
$2^n\exp(-n^{-3/4}\binom t2)=o(1)$. By Markov's inequality we can
simultaneously have fewer than $n/2$ triangles and no such set.
Delete one point per remaining triangle, then choose a component
with at least the resulting ratio by additivity.

Blow up each vertex of $R$ into $l\ge m$ independent twins with
complete cross edges on old edges. Join this block to the common
group by a matching of size $m$. The new edges are bare, no row of
$D$ changes, and connectivity after fewer than $m$ deletions
persists. The added block has order $l|R|$ and contributes at most
$l\alpha(R)$ to a safe set. Taking $l$ large proves the claim.
No assertion of full Ramsey order follows from this ratio.

### 8.2. A genuine obstruction to every independent tree choice

Use one core, add a bare neighbour $b$ of $r$, and for each old
core point $v\ne r$ add a pentagon
$$
                 b,u_v,t_v,t'_v,u'_v,b
$$
with private interiors and just the extra edge $t_vv$. The only
triangles are in the core, so all additions are bare, the host is
K₄-free and noncolourable, and deleting $r$ suffices.

In **every** $K$ and every independent $D\supseteq B=\{b\}$ with
at least two points, $b$ is isolated in (3). Each possible partner
has a bare length-three path to $b$. For $v$ use $u_v,t_v$, for
$t_v$ use $u'_v,t'_v$, and for $t'_v$ use $u_v,t_v$. The $u$ points
are already neighbours of $b$. Both internal vertices of each
path are outside $D$ by independence. Their edge remains even under
link completion. For $D=\{b\}$ the intact core prevents (1) even
on a fresh signing.

Nevertheless delete the five points of **one** such pentagon from
$K$. Every independent set in the remainder can take $u_v,t'_v$
in $K$, leaving cap at most $C-2$. Use a fresh pentagon disjoint
from this nonempty remainder and the different-component merge
of §1. This gains six after losing five, at cap $C$. Thus even
optimising the independent tree test over all sides is insufficient.
This example does not exclude (4) or arbitrary comparison.

### 8.3. Comparison with the live examples

The common root and the forced cycles come from 31. The added
vertices here do not implement its adaptive scores, selectors or
switches. In the original [31 §§3–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md)
family, opposite-centre witnesses make link hits critical and an
unchanged side fails for every new row. One old addition or erasure
suffices. In [31, Two §§6–7](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/Two.md)
even unrestricted additions alone fail. In an ordinary switch erase
representative pairs $(7,8),(10,11)$ and use the six prescribed
representatives as contacts. The hit on the original maxima pays
sets using the new point. Using a deleted pair instead leaves a
singleton contribution in one class and the spare switch size pays
the old sets. That common two-change escape differs from the two
switch erasures across layers in [Walk §4](../36-synthesis/Walk.md).
All are compatible with our results. A large bare set prevents simply
deleting the shared cycle point and applying the adjacent split, and
none of the new constructions imposes a budget of one old edit.

## 9. First open implication and hand-off to synthesis

Use §§2–5 as sufficient tests below or at full order. At full order
apply §6 to the stated optimum and §7 separately to **every**
admissible side. Nothing here forces a degree-two vertex or one
private triangle per hit. In particular the propagation obstruction
and absence of marked degree-two vertices have not been shown
incompatible even in the singleton case.

The first cost left by §3 is four. Here is a more specific question
for the one-bare branch of that cost. Write $B=\{b\}$ and
$A=\{x,y,z\}$. A failure requires exactly one red edge inside $A$,
say $xy$. A two-edge path is impossible since replacing the middle
point by its blue link neighbours gives an independent cover, and a
triangle is impossible. Replacing $x$ alone by its blue neighbours
must fail against $z$, since none can see $y$. Thus $z$ has a red
contact in $P_x$ and $xz$ is absent in the host. Likewise $z$ has a
red contact in $P_y$ and $yz$ is absent. Here and below use the
notation of §3 on $T=K-\{b,x,y,z\}$, extending it to $R_b,R_z,P_z$.

There must be an edge between $R_b,R_z$ by §4. There must also be
an edge between $R_z,P_z$. Otherwise add all $zP_z$ to $K$. There
is no interference at $b,x,y$ since none sees $z$, and the new row
is independent on $T$. The remaining blue link edges are covered by
$x,y$, which §3 handles. These two necessary edges serve different
purposes.

**Next test.** In the four-cycle of §3 choose an independent
$Z\subseteq R_b\cup R_z$ and attach a fifth site to $Z$ alone.
This works exactly when

* $Z$ meets each $(C-1)$-top of $T$ missing at least one of
  $R_x,P_x,R_y,P_y$,
* $Z$ meets each independent $(C-2)$-set of $T$ missing
  $R_x\cup P_x$ or $R_y\cup P_y$.

Indeed these are precisely the old parts of independent $C$-sets
using a single site or an opposite pair before the fifth site is
added. A $C$-set cannot use zero sites. The **whole** union $R_b\cup R_z$
hits every listed demand. A top missing it could take $b,z$ in
$K$, and a smaller demand missing it could also take $x$ or $y$
respectively. The issue is simultaneous independence. Both rows
are independent, so it suffices to take their intersection and the
endpoints selected by a single independent set in the bipartite
graph of cross edges on the two differences.

**Two simultaneous obstructions in one demand.** First add every
addable $zP_z$ edge, as in §2. This leaves $T$ unchanged and $A$
remains a cover. Use the revised rows and colours below. In a
failure every remaining $p\in P_z$ has a retained neighbour in
$R_z$, because all retained neighbours of $z$ lie in $T$.

Every demand missing $R_z$ also meets $P_z$. For a top, otherwise
add $z,r$. For a smaller demand missing $R_i\cup P_i$, add $z,i,r$.
Here $iz$ is absent, the other two site pairs are marked, and all
possible root triangles are excluded by the row avoidances and the
cover. Both additions would be safe.

Now try $Z=R_z\cup(R_b-N_K(R_z))$, where the neighbourhood is
the union of open neighbourhoods. This row is independent. Failure
gives one listed demand $S$ missing $Z$. Thus $S$ simultaneously
contains $p\in P_z$ and $v\in R_b$, distinct since $b$ sees no
link point. Both have retained neighbours in $R_z$. This supplies
a blocking triangle for $zp$ and a retained length-three path from
$z$ to $b$ with their points $p,v$ on the **same** independent
trace. The witnesses in $R_z$ could coincide. This applies anew
after either orientation and every choice of the indicated cover.

Can the linked full-order constraints force a passing fifth row on some
realisation of the one-bare cost-four case, or pay by another
rewiring if all choices fail? No implication from isolated rank
tests to that common choice is claimed. Even resolving this branch
would leave zero-bare cost four and the higher costs. The unrestricted
bridge needs a comparison for every remaining host, with no
requirement to keep a particular side or vertex labelling.

## 10. Provenance and verification scope

The refreshed source `research/rr-36-synthesis` was
`382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, exactly the supplied
reference. The assigned branch `research/rr-40-one` was absent and
was created at that commit. Git transport failed certificate
validation. The GitHub connector supplied the isolated branch and
the sparse reading checkout, with the 31 report kept separately at
`dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500`. The nine requested
input files were checked against their Git blob hashes. The prior
[Blocker](../../Traces/Blocker.md), [Joint](../../Traces/Joint.md)
and [Paired](../../Folding/Paired.md) restrictions use the same
distinction between the actual sides and arbitrary edited graphs.

All new mathematical claims are paper proofs. No finite search,
negative computational result, numerical endpoint, solver assumption
or new kernel-checked result is used. In particular §8 gives
parametric witnesses by construction, with universal obstructions
proved directly. There is no search input, timeout or computational
certificate. To check the publication from a clone of the fork with
Git, run the following after publication. The expected results are
one parent equal to the base, one added file at the path below,
and no whitespace errors.

```sh
git fetch --no-tags origin refs/heads/research/rr-40-one
head=$(git rev-parse FETCH_HEAD)
base=382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b
test "$(git show -s --format=%P "$head")" = "$base"
git diff --name-status "$base" "$head"
git diff --check "$base" "$head"
git diff "$base" "$head" -- RamseyRelative/Parallel/40-one/README.md
```
