# Bare replacements in the intrinsic graph

**Round 4, report 38.** Let $G$ be finite, simple and $K_4$-free, with
$S(G)\le C$ for an integer $C\ge1$. An edge in a triangle is marked.
Every other edge is bare. A safe set contains no triangle or bare edge. Throughout
this report a graph named as the host of a safety test supplies **its own**
marks. There is no walk or fixed signing in the replacement theorem.

**Main results.**

* At a first failure of minimum marked size, every marked edge $ab$ has
  a common neighbour $x$ such that, in the link of $x$ with the **edge**
  $ab$ removed, the components of $a$ and $b$ both contain odd cycles.
  They may be the same component. This holds even after successively
  peeling private edges, with links taken in the current graph.
  There is a stronger test using actual safe traces at every rank.
* In that same minimum host, every subset $U$ of marked edges meets at least $|U|$ distinct triangles.
  In equality **each** of those triangles occurs as the only triangle in
  some bare-free $(C+1)$-set. In fact the triangle versus marked-edge
  matrix has full column rank with *any* strictly positive incidence
  weights. [Rigidity](Rigidity.md) proves these paper results.
* **Simultaneous failure of the bare replacements alone is possible.**
  There is a graph $P$ of order 42 and exact cap 16 such that after
  deleting **any** one or two vertices, every independent row misses at
  least three intrinsic 16-sets. Even one new bare vertex is impossible.
  The finite certificate and its separate exhaustive verifier are described
  in [Examples](Examples.md). That graph is signable. Section 4 below
  transfers the obstruction to a host containing **any prescribed** finite
  $K_4$-free graph, preserving noncolourability when present. The examples
  lie below the first-failure order.

The order hypothesis matters. Write $M=M_3$, with $M(0)=0$. At a first
failing cap choose order $n=M(C)+1$ and minimize the number of marked
edges **among all capped $K_4$-free graphs of this order**. This is
legitimate by induced restriction. A safe set in an induced graph stays
safe in the larger graph. Every such host is noncolourable, since one
side of a good signing would give a triangle-free comparison. A successful
replacement touching a triangle contradicts minimality. No comparison at
a smaller cap is assumed to preserve any vertices, edges or safe sets.

## 1. Exact test for a fixed deletion

Delete $D$ and form $H=G-D$. Compute the bare pairs of $H$ afresh.
Write $\mathcal T_s(H)$ for **all** intrinsically safe $s$-sets of $H$,
including those lying in no larger safe set. Write
$$
 r_H(W)=\max\{|T|:T\subseteq W,\ T\text{ safe in }H\}.
$$
Here $W$ restricts choices, with no second recomputation. In particular
$r_H(W)$ can exceed $S(H[W])$.

**Bare batch lemma.** Keep $H$ induced. Install a graph $J$ on $|D|$
new vertices and prescribe their neighbourhoods $A_i$ in $H$.
All new edges are bare and the output has cap at most $C$ exactly when

1. $J$ is triangle-free, each $A_i$ is independent in the **whole** $H$,
   and $A_i\cap A_j=\varnothing$ whenever $ij\in E(J)$.
2. For every independent $I$ in $J$,
   $$
     |I|+r_H\left(V(H)\setminus\bigcup_{i\in I}A_i\right)\le C.
     \tag{1}
   $$

Indeed the three local conditions exclude precisely the triangles with
three, one and two new vertices respectively. Thus no old edge regains
a triangle, every new edge is bare, and the output is $K_4$-free.
For fixed new part $I$ all selectable old parts are exactly the sets
in (1). The empty part passes by restriction. Every surviving marked
edge was marked in $G$. If $D$ meets a triangle, at least its two
edges incident with a deleted vertex have gone, so the drop is strict.

Call an independent subset of $H$ hitting $\mathcal T_C(H)$ a **row
hitting the tops**, and denote the family of all such rows by $\mathcal R$.

* For one deletion success is exactly $\mathcal R\ne\varnothing$.
  Failure says every independent set misses a top. We call this
  *blocked* at $C$. It implies $S(H)=C$.
* For two deletions choose $A,B\in\mathcal R$, allowing repetition.
  An edge works exactly for disjoint rows. A nonedge works exactly
  when $A\cup B$ hits $\mathcal T_{C-1}(H)$, the nears.
  Thus in a failure **every ordered pair** in $\mathcal R^2$ intersects
  and misses a near jointly. This includes the case $\mathcal R$ is
  empty. If $S(H)<C$, the empty rows with the new edge work.
* A recurrence for arbitrary batches uses the forbidden sets
  $\mathcal F$ of $H$ (bare pairs and triangles). On choices $W$ with
  no empty forbidden set, branch at $v\in W$ by omitting it, dropping
  clauses containing $v$, or taking it, removing $v$ from every clause
  and adding one to the answer. In either branch remove $v$ from $W$.
  Discard clauses using unavailable points initially. An empty clause
  gives $-\infty$, and no clauses gives $|W|$. Taking the maximum
  computes $r_H(W)$ by induction. One may append vertices to $J$,
  branching over independent earlier neighbours having disjoint rows
  from the new row. Reject any failed (1) immediately, since the same
  independent subset and its old choices persist.

In particular, for a fixed first row $A$ a second row either hits all
tops inside the domain $V(H)-A$ (intersect the demands with the domain),
or hits the tops and every near missing $A$ in the full domain. An empty
projected demand is fatal to that branch only. This is the intrinsic
counterpart of the [ordinary row test at 32 §§1,5](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md).
A graph obtained by deleting row conflicts as in [Joint](../../Traces/Joint.md)
would require a fresh safety analysis here.

## 2. What the original two vertices actually forbid

Let $D=\{u,v\}$. For $i=u,v$ put $P_i=N_G(i)\cap V(H)$, let $B_i$
be its **original** bare contacts there and put $L_i=H[P_i\setminus B_i]$.
The vertices in $B_i$ are isolated in the full link $H[P_i]$.
Let $D_i$ consist of the edges of $L_i$ still marked in $H$.
For every intrinsic trace $T$ compute
$$
 e_i(T)=[T\cap B_i=\varnothing\ \text{and}\ E(L_i[T\cap V(L_i)])=\varnothing].
 \tag{2}
$$
This is exactly safety of $T+i$ in $G$. On these traces the edge test
can equivalently use $D_i$, since a newly bare link edge cannot occur.
Both returns together require both bits, $uv$ not bare, and, if
$uv$ is marked, $T\cap Q=\varnothing$ for $Q=N_G(u)\cap N_G(v)$.

| Bits | Possible rank | Necessary reason for failure to extend |
|---|---|---|
| 00 | up to $C$ | a bare contact or a link edge on **each** side |
| 10 | up to $C-1$ | such a blocker at $v$ |
| 01 | up to $C-1$ | such a blocker at $u$ |
| 11 | up to $C-2$ unless joint return fails | at rank $C-1$, either $uv$ is bare or $uv$ is marked and $T$ meets $Q$ |

These are upper bounds. For example on a triangle $uab$ with an
isolated $v$, the inherited trace $\{a,b\}$ is safe and blocks $u$,
but in $H$ it contains the bare edge $ab$. The trace itself disappears.
Even a trace which remains safe can lose extensions **inside** $H$.
The bits in (2) always refer back to $G$.

**Link test.** Choose independent $I_i$ in $L_i$ meeting every edge
of $D_i$. Then $A_i=B_i\cup I_i$ hits every top, and a trace avoiding
it has $e_i=1$. Thus the following suffice.

* For nonadjacent $u,v$, both choices suffice with no compatibility
  condition. Use a nonedge. A missed near would return both vertices.
  In particular the pair works if every edge in either link has all
  its triangle witnesses among $u,v$. This includes two nonadjacent
  apices over the same triangle-free graph with no further
  support of its edges. The only link edges losing their mark on passing
  from $G-u$ to $H$ for the $u$ test have common-neighbour set exactly
  $\{u,v\}$. This is genuine extra freedom over a single deletion.
* For marked $uv$, disjoint choices work with an edge. Choices covering
  all of $Q$ jointly work with a nonedge. No link edge retained as an
  edge of $L_u$ can lose $v$ as an additional witness, since that
  would give a $K_4$. The link vertex $v$ itself is gone.
* For one deletion the same argument needs just one independent cover
  of the still-marked link edges. A bipartite link always works.
  A cover need only meet edges occurring in relevant traces, but its
  independence is tested on **all** link edges.

**Two useful improvements for a marked pair.** If $B_u=\varnothing$
and $L_u$ is bipartite, its two classes are disjoint rows each hitting
all tops, independently of $L_v$. With $B_u$ present one may put it
in both rows and use a nonedge if the nears avoiding all of $P_u$
can be hit by additional contacts preserving row independence.

If both $L_i$ are bipartite, put
$$
 Q_*=\{q\in Q:uq,vq\text{ each lie in at least two triangles of }G\}.
$$
Then $|Q_*|\le3$ suffices, **even with bare contacts on both sides**.
Choose one class of each nontrivial component independently and uniformly,
omitting isolates. For $q\notin Q_*$ at least one link makes $q$ isolated.
Each $q\in Q_*$ costs probability $1/4$ of a collision, and the only
possible collisions are on $Q$. Hence some orientation has none.
At $|Q_*|=4$ failure forces, for every orientation, one point in
each of the four cells of the two colourings on $Q_*$. Otherwise
flip either whole colouring as necessary to get a vacant collision cell.

**A unique triangle needs special care.** Suppose $uv$ is only on
$uvq$. In the full $u$-link, $v$ is a leaf at $q$. A cover for $u$
in the pair test extends to a one-deletion cover by including $v$
if $q$ was omitted. This also holds at $v$. So this link-cover method
alone cannot solve the private pair after both single tests fail.
Arbitrary rows in §1 are still available. [Rigidity §1](Rigidity.md)
forces a real 11 near through $q$, and its §3 forces two odd-cycle
conditions at $q$. [Examples §3](Examples.md) shows that even
criticality of the private edge does not suffice locally.

## 3. Disjoint maxima and equality

The following paper statements distinguish two different equalities in
[Blocker §1](../../Traces/Blocker.md). For $X$ write $N(X)$ for the
union of its open neighbourhoods, specifying the graph when needed.

**Inside a particular maximum.** Let $T$ be safe of size $C$ in
a capped graph $H$, let $A$ be independent and disjoint from $T$,
and put $D=T\cap N_H(A)$. In $D$ forbid the set $F$ of vertices with
a bare contact to $A$ in $H$. On $D-F$ form $K$ from the edges having
a common neighbour in $A$. Then
$$
 |D|\ \ge\ |A|+\alpha(K). \tag{3}
$$
Indeed $(T-D)\cup A\cup U$ for $U\subseteq D$ is safe exactly when
$U$ avoids $F$ and is independent in $K$. Independence of $A$ excludes
triangles with two points of $A$, and $T-D$ has no contact to $A$. This
proves (3), with equality exactly when a largest allowed $U$ gives
another maximum. Equality in the weaker $|D|\ge|A|$ requires $D=F$
and the exchange with $U=\varnothing$ to be maximum. Applying the
weaker inequality on each subset gives Hall's matching into $T$.

In fact for any two safe sets $P,T$ with $|T|=C$ and any
$X\subseteq P-T$ one has
$$
 |N_H(X)\cap(T-P)|\ge |X|.
$$
After removing these neighbours one may insert $X$. Any new forbidden
pair or triangle would either lie in $P$ or use a removed cross edge.
Thus two maxima have a perfect matching across their differences.
Blockage supplies a disjoint maximum for an **independent** row. It
does not supply one for an arbitrary safe maximum.

**Rows from either deleted link.** Let $i$ be one of one or two
deleted vertices. With §2 notation, take $A=B_i\cup I$ for any
independent $I$ in $L_i$. Let $T$ be intrinsic in $H$, of size
$C-k$, missing $A$, and put $J=T\cap P_i$. For every $X\subseteq A$
put $D_X=N_H(X)\cap(T-J)$. Then
$$
 |D_X|\ge |X|-k. \tag{4}
$$
The proof now works in **$G$**. The whole neighbourhood $N_G(i)$ is
safe by $K_4$-freeness and the triangles through $i$. Thus $J\cup X$
is safe, and $(T-D_X)\cup X$ is safe by the cross-edge argument.
For exact equality, on $D_X$ discard vertices having a $G$-bare contact
to $X$ or forming a triangle with one point in $X$ and one in $J$.
On those left put edges for common neighbours in $X$. The independence
number of this graph can be added on the right of (4), by the same
test as in (3). Equality in (4) holds exactly when $(T-D_X)\cup X$
has size $C$. Then **every** point of $D_X$ must have one of the two
indicated obstructions.

If $I$ is maximal independent in $L_i$, then $J\subseteq N_H(A)$.
Consequently
$$
 |N_H(A)\cap T|\ge |A|+|J|-k.
$$
For a missed top, $J$ contains a still-marked edge. The lower bound
is at least $|A|+2$. Equality at $|A|+2$ is precisely the case of a
single edge on two points of $J$ and equality in (4) at $X=A$.
For a missed near with $e_i=0$ it is at least $|A|+1$. These statements
apply **separately on the same trace** for the two rows when both
are missed. The counts need not add. For $X\subseteq B_i$ the
triangle obstruction in (4) is impossible, since a bare neighbour
of $i$ cannot see another neighbour of $i$.

**Joint bound for two missed rows.** Let $A,B$ be independent in $H$,
$U=A\cup B$, and let an intrinsic $(C-k)$-set $T$ miss $U$. Choose
any $Z\subseteq T$. Keep $U_0=\{p\in U:Z+p\text{ is safe in }G\}$.
On $U_0$ put a graph $K$ consisting of every $G$-bare edge and every
edge with a common neighbour in $Z$. Then
$$
 |N_H(U)\cap(T-Z)|\ \ge\ |U_0|-\nu(K)-k,
$$
where $\nu$ is the maximum matching size. Indeed $G[U]$ is bipartite
with $A\cap B$ isolated, so no triangle lies inside it. The singleton
test and independence in $K$ are exactly what is needed to keep a
subset of $U$ with $Z$. By the bipartite matching theorem a largest
such subset has size $|U_0|-\nu(K)$. Remove the displayed neighbours
from $T$ and insert this subset. No forbidden pair or triangle can
cross to the remaining points of $T-Z$, proving the bound. Equality
makes **every** such largest insertion a $C$-set in $G$.
With $Z=\varnothing$ only bare edges cost a matching. For the two
maximal link rows take $Z=J_u\cup J_v$. Now all of $Z$ is in $N_H(U)$,
so add $|Z|$ to the right for the bound on $|T\cap N_H(U)|$. This
keeps the two link traces even when contacts overlap.

**Equality in the whole graph.** Suppose $H$ is blocked, $A$ is
independent and $B=N_H(A)$ has size $|A|$. Every maximum avoiding
$A$ contains $B$ by (3). Thus $B$ is safe and each of its vertices
has a bare contact to $A$. Put $Y=H-(A\cup B)$. For any independent
$I$ in $Y$, a maximum missing $A\cup I$ has the form $B\cup T$.
The set $T$ is intrinsically safe in $Y$. A lost triangle witness
for an edge in $T$ cannot be in $A$ by anticompleteness or in $B$
by safety of $B\cup T$. Conversely a safe set of $Y$ extends by $A$.
Hence $Y$ is blocked at $C-|A|$, even using just the maxima extending
by $B$ in $H$. Every maximum of $H$ splits in these two sizes.
Indeed its part in $Y$ can take $A$, and its part in $A\cup B$ can
take any fixed $T$ above, since a crossing violation could only use $B$.

The isolated balanced complete bipartite conclusion fails. On
$A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$ take the three matching
edges, $a_1b_3$ and the triangle $a_3b_1b_2$ only. The matching is
bare, the cap is three and $A,B$ are safe. An independent row avoiding
$B$ misses $B$. If it meets $b_1$ or $b_3$, it misses $a_1,a_3$ and
some endpoint of $a_2b_2$, a safe triple. Otherwise if it meets $B$
it misses $\{a_2,a_3,b_1\}$. This is a blocked tight example with
an edge in $B$ and a triangle in the component.

**Where the order bound enters.** If a set $U$ hits every intrinsic
top of $H=G-D$, then $S(H-U)\le C-1$. Thus at first failure
$$
 |D|+|U|\ge 1+M(C)-M(C-1).
$$
In particular use the **whole** of a safe maximum if it has no
disjoint maximum. More generally for $1\le j\le C$, hitting every safe $(C-j+1)$-set
gives the same bound with $C-j$ in place of $C-1$.

For a nonempty ambient-safe $A\subseteq V(H)$ of size $a$, the
anticomplete remainder $H-N_H[A]$ has intrinsic cap at most $C-a$.
This gives, with $d=|D|\le2$,
$$
 |N_H(A)\setminus A|\ge 1+M(C)-M(C-a)-d-a
 \ \ge\
 \begin{cases}2a+1-d & a<C,\\ 2C-d & a=C.\end{cases} \tag{5}
$$
For completeness $M(b+1)\ge M(b)+3$ for $b\ge1$. To a nonempty
triangle-free graph at cap $b$ add a path $x,y,z$, join $x$ to an
old $w$ and $z$ to $N(w)$. An independent set using $z$ omits $y$ and at least
one of $x,w$. After forgetting $xw$ replace $z$ by the missing one,
which works since all of $N(w)$ are absent. Without $z$ the bound
is immediate. Iterate from $M(1)=2$. This uses no four-unit gap.

Thus whole-neighbourhood equality is impossible after one deletion
and after two except possibly at a singleton. Here $C\ge5$, since
there is a triangle and the one-deletion test forces a nonbipartite
triangle-free link, of size at most $C$. In the singleton exception
(5) forces gap three and degree exactly three in $G$, with both
deleted vertices adjacent to the singleton. That vertex lies on
no triangle, by the same link test. In particular the exception is
impossible for two deleted vertices on a common triangle.

## 4. Simultaneous failure, including noncolourable hosts

The following deduction uses the verified finite property of $P$ in
[Examples §1](Examples.md). For **every** nonempty finite $K_4$-free
graph $F$ take one copy of $P$ per vertex of $F$, choose a single
port in each copy and put precisely the edges of $F$ on the ports.
There are no mixed triangles, so the graph is $K_4$-free and the marks
in each copy and on $F$ are unchanged. Its exact cap is $16|V(F)|$.
The upper bound follows by restriction to each copy, since no internal
edge gains a new witness. Take a maximum avoiding the port in each
copy for equality. The graph is signable iff $F$ is, since the copies
are signable and the triangle systems are separate.

Delete at most one point per copy, allowing **one** exceptional copy
to lose two. Given any independent row on the remainder, in each
ordinary copy avoid that row, the deletion and the port. This is
possible by the finite result applied after deleting the union of
the local deletion and the port, of size one or two. Intrinsic safety
lifts back to the actual remainder of that copy. In the exceptional
copy avoid the row and both deletions, with no port constraint.
The union is intrinsically safe in the remainder since it uses at
most one port. It misses the row at full cap. This holds for **every**
row, including rows crossing copies. Hence no nonempty bare batch
can restore these deletions. In particular all singletons and pairs
fail simultaneously, as does every nonempty deletion confined to
the ports. Taking $F$ with a private triangle edge preserves it, and
one may also include any noncolourable $K_4$-free core.

These graphs already admit a comparison by taking the disjoint
union of one signed side per copy, ignoring the port edges. In fact
$42t<3(16t)-1\le M(16t)$ for $t\ge1$. The construction therefore
refutes an order-free exchange principle even with noncolourability.
It does not refute the Ramsey-relative comparison.

## 5. Hand-off

**First open implication.** At order $M(C)+1$, under the smaller-cap
hypothesis, can the rigidity conditions and (5) still coexist with
blockage at every single triangle vertex and the pair failure condition
of §1 at every pair meeting a triangle? I have no contradiction at
that order. For synthesis, first use [Rigidity §3](Rigidity.md) on
each edge with one or two supports. It separates shared-neighbour
demands that must be checked on genuine nears from demands certified
by one deletion alone. Use (4) on each missed trace, then (5) on
the anticomplete remainder. The finite example rules out replacing
this last order-sensitive step by noncolourability alone or by the
absence of a successful one- or two-pair edit alone.

**Provenance and verification.** Source `research/rr-36-synthesis`
refreshed at `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, identical
to the requested reference. Direct Git transport failed TLS certificate
validation. I used the GitHub connector for a new isolated
`research/rr-38-exchange` branch at that SHA, with a local sparse
snapshot of the readings checked by blob IDs. The earlier 32 report
was read separately at `8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088`,
README blob `dd0ac409ff30a259affe3d0ff6301f8a8aa98e12` in the
[36 ledger](../36-synthesis/Sources.json). Related inputs include
[36](../36-synthesis/README.md), [induction](../../README.md#target-and-induction),
[Contact](../../Contact.md) and [Critical](../../Folding/Critical.md).
All proofs here are paper arguments except the explicitly finite
premise in §4 and the other finite checks in [Examples](Examples.md).
That file gives the inputs, commands, limits and transcript.
There is no new kernel-checked result or numerical endpoint.
