# 112 · Which dense collections can block a compulsory selection?

These are paper results. The new restriction is on **where the surviving
conflicts can occur**, even when the triangle counts in [Parity §3](Parity.md)
are arbitrarily large. The argument lets some conflict edges be erased
as long as the selection must avoid their endpoints in the required way.

* Every basis in §1 must resist an independent guard. In particular
  the private rank defined there is at least two.
* At rank two the contributing pairs must run between two groups of
  $W$ contacts and two disjoint groups of $B$ contacts. The two $W$
  groups are completely joined by edges **bare in $D$**. They use
  disjoint nonempty subsets of the four $Q$ labels when $U$ is empty.
  Each contributing pair can be forced to be the **only** private
  conflict on a compulsory selection.
* Each group needs a connected dense collection containing **all**
  its pairs, with the other group left unprotected. Thus a dense
  collection elsewhere in the graph does not settle even rank two.
* Section 4 gives two further restrictions from global mark minimality
  in the original graph, accounting for witnesses outside $D$.

I do not prove the two-group alternative impossible in general or
exclude higher ranks. The common one-point criterion below is conditional.

## 1. Concentrating conflicts on any basis

Use the fixed hypotheses of [Upper §1](Upper.md), including $J=\varnothing$,
the original $D$, the shared witness and the restricted independent
rows $S,U\subseteq W$ at 6 and 12,14 respectively. Write
$D_0=D\setminus(A\cup Q\cup S\cup U)$. As before one may take
$S=\{s_u\}\cap W$, $U=\varnothing$ and reserve $f=s_x$ when in $W$.
For the private argument below we can use the whole free row at 0,3.
The graph before erasure is $G[D]$ unless otherwise stated.

Take the real matrix $M$ with one row per triangle and one column
per edge, entry one for incidence and zero otherwise. Include zero
columns for bare edges. For any set $P$ of designated edges let
$F=E(G[D])\setminus P$ and let $v_e$ be the image of column $e$ in
the quotient by the span of the columns in $F$. Put
$$
 r(P)=\operatorname{rank} M-\operatorname{rank} M_F .
$$
A basis $K\subseteq P$ means that the $v_e$ for $e\in K$ form a
basis of the span of the designated images.

**Batch.** Give the coordinates on $P\setminus K$ any prescribed
real values. One can solve $Mh=0$ with those coordinates, since the
columns in $F\cup K$ span the column space. Normally use $-1$
on every nonbasis designated edge. Erase the positive edges in
one batch. Always set coordinates of originally bare edges to
zero before erasing. A touched triangle has both signs. Every
negative edge becomes bare, and every lost triangle has a retained
bare edge. Thus intrinsic safety lifts as in [Parity §1](Parity.md).
An originally bare edge remains bare. All designated edges outside
$K$ are therefore forbidden pairs for the edited selection. A basis
edge with positive coordinate may be selected as a nonedge. It is
essential to keep counting it as an original conflict.

**Common one-point test.** Take $P$ to be the true supported pairs
of the hub and one private quartet on $D_0$ off $f$. Suppose their
singletons off $f$ are covered by $b\in W\cap D_0$, $b\ne f$.
If the designated images incident to $b$ span all the images,
choose a basis among them. After the batch, $b$ covers both families
off $f$. The switch in [Upper §1](Upper.md) contradicts minimality.
When there are no such singletons, rank at most one suffices since
every pair meets $W$. More generally one may use only conflicts
occurring on admissible selections before imposing the free row.
This criterion applies without any bound on triangle degrees.

**Private basis test.** Fix $t\in L$ and now use
$$
 Z=D\cap N_G(t),\qquad P=E(G[Z]).
$$
This larger set is convenient for the ambient comparison in §4.
Pairs outside $D_0$ have no payment obligation. For a stronger
local test one may instead use just all originally supported pairs
inside $Z\cap D_0$. The proofs through §3 work with either convention.
Write $r=r(P)$.

For **any** basis $K$, there is no independent set in $W\cap D_0$
covering the basis pairs inside $D_0$. It suffices here to use
points of $Z$. Indeed guard such a cover and the bare contacts of
$t$ in $D_0$ at both 0 and 3. These contacts are isolated in the
original link and lie in $W$. The edited graph with the fifteen
sites has smaller mark count at the same order. By global minimality
the ordinary payment forces an intrinsically safe exterior selection
of size $C-3$ in the edited graph, missing the free row and outside
$A,Q,S,U$. It lifts to the original $D$ and must block $x,y,v,t$.
All remaining conflicts would have to be basis pairs, a contradiction.

Here and below the same argument works with a free row independent
only **after** erasure, provided it lies in $W\cap D_0$ and includes
the indicated bare contacts. Indeed the rows of the output need
independence only there. Completion of missing unsupported $B,H$
pairs is done after erasure and does not touch this free row.
All previously bare edges remain bare. The ordinary payment and
the returns use the lifted selection in the original graph. In
particular every forced selection has the common witnesses with
$p$ and the selected points of $H$ in the sense of [Supplement §1](Supplement.md).

Every private pair in $D_0$ meets $W$ because $t$ misses $H$
and $B$ is independent. Thus $r\ge2$. More precisely, even if we
include additional designated pairs outside $D_0$, the number of
basis pairs **inside** $D_0$ must be at least two for every basis.

## 2. The exact restriction at rank two

Suppose $r=2$. Call a column active if $v_e\ne0$. Any active column
extends to a basis, so every active pair is in $D_0$. Two
nonparallel active columns form a basis.

### Two groups

Both edges of any basis must have one end in $B$ and one in $W$.
In fact if one has two $W$ ends, take a $W$ end of the other.
It either covers both pairs or misses at least one of those two
ends by triangle-freeness of $G[Z]$. This would give an independent
cover. For two $W,B$ pairs the $W$ ends must be different and
adjacent, by the same test.

Consequently there are exactly two parallel classes $P_1,P_2$ of
active columns. Three classes would give a triangle of $W$ ends in
$Z$. Let $W_i,B_i$ be the sets of occurring ends in $P_i$.
The $W$ sets are disjoint and completely joined. Each is independent
since the other is nonempty and $G[Z]$ is triangle-free. No point
of $B$ meets both groups of $W$ ends by the same argument. In
particular $B_1,B_2$ are disjoint.

**Every cross edge $uv$ with $u\in W_1,v\in W_2$ is bare in the
original $D$.** Suppose it has support. It belongs to $P$ and its
image is zero since it has two $W$ ends. Pick the basis consisting
of one pair at $u$ in $P_1$ and one at $v$ in $P_2$. Prescribe
$+1$ on $uv$ and $-1$ on all other nonbasis designated edges.
Now $u,v$ are independent after erasure. Guard them together
with the bare contacts of $t$. The erased pair $uv$ itself is
covered, as are the two basis pairs. All other conflicts are
forbidden. This contradicts the same compulsory-selection argument.
Thus $u,v$ have no common neighbour anywhere in $D$.

**Attachment to the restricted rows.** Each point of $W_i$ sees
$A\cup S$ and $Q\cup U$. Otherwise choose a basis using this point
and add it to the corresponding restricted row, putting the other
basis endpoint in $W$ in the free row. The new additions are
disjoint. The bare $t$ contacts can still go in the free row, and
the ordinary payment still holds. The batch of §1 again gives a
contradiction. Since the cross edges are bare, the two groups have
disjoint neighbourhoods in $D$. In particular for $U=\varnothing$
they need disjoint nonempty subsets of the same four points of $Q$.
No member of $W_i$ is an old $x$ contact, since it sees a point of
$B$ and $N(x)\cap R$ is independent.

### A selection for each edge

For any $e\in P_i$ and $g\in P_{3-i}$ use the ordinary negative
prescription on every nonbasis edge for $K=\{e,g\}$. Guard the
$W$ end of $g$ and the bare contacts. The forced selection must
contain both ends of $e$ and no other true private conflict. It
avoids **all** of $W_{3-i}$ because of the bare cross edges.
The selection may depend on $e,g$ and the batch. With the same
batch the roles can be reversed by changing the free row. Neither
basis coefficient can be negative.

Thus the two classes are in fact positive rays. In coordinates on
the two basis vectors, the coefficient of $e$ in the solution is
the sum of the multiples of $v_e$ from the other members of its
class when they are all prescribed $-1$. Each negative prescription
can independently be replaced by any strictly negative value.
A negative multiple would make the coefficient of $e$ negative
by increasing the magnitude of just that prescription. A class
of size one gives coefficient zero.

## 3. Two rooted dense collections, not necessarily disjoint

Still suppose $r=2$. First make a common preliminary edit. Prescribe
$-1$ on all zero-image designated columns and zero on every active
one. Solve using the free columns alone and apply §1. Call the
result $D^*$. All zero-image pairs are now bare.

For each $e\in P_i$ there is no partial signing on $D^*$ that
makes $e$ negative and gives no positive to $P_i$. Edges of the
other class are unrestricted. In fact $e$ must still be marked.
Here is the proof of both statements.

Take $g\in P_{3-i}$. From the original matrix force $-1$ on
$P_i\setminus\{e\}$ and zero on the other class and on the
zero-image pairs, solving with the basis $e,g$ and free columns.
The required coefficient of $g$ is zero. Restrict the resulting
signs to triangles still present in $D^*$. This is a valid partial
signing because each surviving triangle is an original triangle.
If an earlier signing as above has already made $e$ negative,
fill its blanks by these restricted signs. Every previously touched
triangle stays split. All of $P_i$ now become or stay bare. The same
argument works if $e$ was already bare in $D^*$, simply ignoring
its coordinate. Guard $W_{3-i}$ together with the bare contacts
of $t$. This is independent in the original graph and rules out
the other class. No private conflict remains, impossible.

**Rooted consequence.** For each $i$ there is an edge-connected
collection $\mathcal T_i$ of triangles of $D^*$ containing **every**
edge of $P_i$. With just $P_i$ protected it admits no nonempty
partial signing respecting the protection. It satisfies
$$
 \sum_{h\in E(\mathcal T_i)\setminus P_i}
       \bigl(d_{\mathcal T_i}(h)-2\bigr)\ \ge\ 10 ,
 \qquad d_{\mathcal T_i}(h)\ge2\quad(h\notin P_i).
$$
If $|P_{3-i}|>1$ this collection contains no edge of $P_{3-i}$.
If $P_i$ is a singleton its edge cannot be touched by **any**
partial signing of $D^*$, since the signs could be reversed.

To prove this, fix $e\in P_i$. Choose a smallest collection
containing $e$ on which no respecting signing makes $e$ negative.
Require signs only on edges occurring in the collection. A
nonempty respecting signing would leave $e$ blank. On the remaining
untouched triangles either $e$ no longer occurs, so can be signed
negative at once, or minimality allows it to be signed negative.
Filling blanks would contradict the choice. Thus there is no
nonempty respecting signing at all. The collection is connected
by minimality at $e$.

For any other $h\in P_i$ there is a vector in the kernel of the
original matrix taking value $-1$ at $e$, a positive value at
$h$ and zero at all other designated edges. Indeed their images
are positive multiples. If $h$ were absent the restriction would
give a forbidden signing. Thus all of $P_i$ occur. Likewise a
kernel vector exchanging two members of the other class and zero
on $P_i$ cannot touch this collection. This proves the stated
exclusion when the other class has at least two members.

For precision, no free edge can occur just once. Remove its triangle.
If $e$ disappears, sign $e$ negative and that free edge positive.
Otherwise extend a signing making $e$ negative on the smaller
collection, using the free occurrence to split the removed triangle
if needed. Both contradict minimality. This supplies the degree
condition needed in [Parity §§2–3](Parity.md). The free columns
therefore have full column rank with strictly more rows than columns
by the same kernel argument. The exterior signing and the count
of at least eight triangles without a protected edge in Parity §3
apply verbatim, since only edges inside the triangle-free $Z$ are
protected. This gives the displayed ten units. If the two
collections are edge-disjoint the two bounds add in the free-edge
count for the union when neither collection meets the opposite
protected set. No disjointness is assumed.

### A stronger general count

With **all** originally supported private pairs in $Z\cap D_0$
protected, run the maximal respecting batches of Parity §1.
Use the full remaining triangle family, keeping as designated
columns the still marked protected edges. The argument of §1
on this edited graph again gives $r\ge2$. Indeed no original
target has been erased, and all targets that lost support stay
bare. Only original independent guards are needed for this rank
bound. Every free column among occurring edges is independent
of the other free columns, since a kernel vector on them would
give another respecting signing.

Write $T$ for the number of remaining triangles, $F'$ for the
occurring free edges, and $n_0$ for triangles containing no
protected edge. We have $T\ge |F'|+r$. A minimal obstruction
as in Parity §3 still gives $n_0\ge8$ in the full family.
Thus, counting on the final graph,
$$
 \sum_{h\in F'}(d(h)-2)=2(T-|F'|)+n_0\ \ge\ 2r+8\ \ge\ 12 .
$$
The positive-part sum on the original unprotected edges is at
least as large. This upgrades the aggregate bound of ten without
claiming twelve inside one minimal collection.

## 4. Constraints from the ambient graph

Return to the **original** $D$ and take $P=E(G[Z])$, including
edges bare in $D$. A local kernel vector need not extend across
the fifteen deleted labels. Here are explicit obstructions required
by global minimality.

Write $L_t=G[N_G(t)]$ and let $H_t$ be the graph on the same
vertices obtained by dropping $P$. Let $R_t$ consist of edges
of $D$ with a common neighbour outside $D$ other than $t$.
Let $\beta$ be the number of bipartite components of $H_t$
on nonisolated vertices of $L_t$, **including** vertices made
isolated by dropping $P$. Discard vertices initially isolated
in $L_t$, since their spokes are bare.

**Dimension bound.** Put $F=E(G[D])\setminus P$ as before and
$k_F=\dim\ker M_F$ after removing the zero columns of $M_F$.
Then
$$
                 \beta+k_F\ \le\ r+|R_t|.
$$

In a minimum-marked graph the ambient triangle-edge incidence
matrix on marked edges has trivial real kernel. A nonzero vector
would split every touched triangle by its signs and give a
same-order strict mark decrease by erasing positives. Assign
weights to the marked spokes at $t$ that sum to zero on each edge
of $H_t$. This gives $\beta$ parameters, by alternating along
components. On every edge in $P$ prescribe minus the sum of
its two spoke weights. Such edges are ambient marked via $t$
even if bare in $D$. Solvability on the triangles in $D$ costs
at most $r$ linear conditions, by projection onto the quotient
in §1. Free entries on intrinsically marked edges then contribute
$k_F$ parameters. Set other free entries to zero. Requiring all
entries on $R_t$ to vanish costs at most $|R_t|$ further conditions.
The resulting weights, extended by zero, sum to zero on all
ambient triangles. Those through $t$ are handled by construction,
those inside $D$ by the solve, and all other triangles meeting
a weighted exterior edge by the boundary conditions. Triviality
of the ambient kernel proves the bound.

**A sign test for each basis.** If $H_t\cup K$ is bipartite, choose
opposite spoke signs on each shore of each component, ignoring
initially bare spokes. For every edge of $P\setminus K$ whose
endpoints got the same sign prescribe the opposite nonzero value
on that edge. Prescribe zero on the remaining nonbasis edges.
Then **no** completion of the solve of §1 can vanish on $R_t$.
Here keep the prescribed values on zero columns of $P$, since
this is an ambient signing. Set free zero columns to zero.

Indeed such a completion, together with the spoke signs, would
split every touched triangle of $G$. At a basis edge the spokes
already split the triangle, so the solved value there is harmless.
All valued edges are ambient marked. This contradicts the same
strict mark descent. In particular if $R_t$ is empty, every basis
must create an odd cycle together with $H_t$. More generally only
boundary coordinates on which the solve can be nonzero matter.

### What a low rank after imposing the boundary would force

Append to $M$ the unit rows that pin each coordinate of $R_t$ to
zero. Define $\widehat r$ by the same rank difference on this
augmented matrix, using the full $P=E(G[Z])$. Thus $r\le\widehat r$.
The basis test still works because a vector in the new kernel
still solves every triangle equation inside $D$. A basis member
bare in $D$ cannot supply a selected conflict, even when it is
nonzero in the augmented quotient. Thus $\widehat r\ge2$ and if
$\widehat r=2$ each basis consists of two supported $W,B$ pairs
with adjacent $W$ ends, by the argument of §2. For any such basis
$K$, the sign test now forces $H_t\cup K$ to be nonbipartite.
Indeed the augmented solve automatically respects the boundary.

There is an explicit alternative. Let $Y_0$ be all private $yv$
tips adjacent to $t$, and put $L_0=Z\cap N(l)$ and
$L_1=Z\cap N(\{w\}\cup Y_0)$, where set neighbourhoods are
unions. At $\widehat r=2$ at least one of the following holds.

1. Some $d\in L_0$ sees a member of $Y_0$.
2. $ut$ is an edge and $Q$ meets both $L_0,L_1$.

If the first alternative fails, $L_0,L_1$ are disjoint, so the
second requires two distinct labels. In particular if $Y_0$ is
empty, $t$ must see $u$ and two different $Q$ points seeing
$l,w$ respectively.

**Proof.** The deleted neighbours of $t$ are precisely $v,w,l$,
the set $Y_0$ and possibly $u$. The hub and all other private
$wl$ tips miss $t$ by clique exclusion at $wl$. The $yv$ row
rules out $yt$. Also $x$ misses $t$ since $t$ sees a basis
endpoint in $B$ and $t,B$ are outside the ten row. The set
$Y_0$ is independent and misses $w$ by clique exclusion at
$yv$ and $vw$ respectively. In the link at $t$, $v$ sees no
point of $D$ by the $yv$ row. No point of $D$ sees both $w,l$.

Suppose the first alternative fails. Ignoring $u$ for the moment,
colour $v,l$ with zero and $w,Y_0$ with one. This respects all
edges among those deleted neighbours, even possible edges from
$l$ to $Y_0$. Colour $L_0$ with one and $L_1$ with zero.
Each basis pair has its $B$ end in $L_0$ and its $W$ end
outside $L_0$ by independence of the old $l$ neighbourhood.
Colour all remaining members of $Z$ zero. These colours respect
$H_t\cup K$ since the only edges kept inside $Z$ are basis edges.

If $u$ sees $t$, its neighbours in this link lie in $Q$. In fact
$t$ is outside the ten row and its neighbours there cannot also
see $u$ by independence at $u$. Of the ten-row labels only $Q$
can be common neighbours here, since $p$ is bare at $u$, $x,y$
miss $t$, $a$ misses $t$ and $l$ misses $u$. In particular
$u$ sees no $Y_0$ member in this case. The $Q$ points are
outside the basis. Those not in $L_0\cup L_1$ can be recoloured
freely before adding $u$. Unless the second alternative holds,
we can therefore extend the colouring to $u$ if needed. This
contradicts the augmented sign test. $\square$


## 5. What remains

The exact open cases after the private rank test are rank two
with the simultaneous restrictions above, and higher ranks for
which **every** basis still defeats the guard test. A high rank
alone does not imply failure. The joint span test in §1 provides
a one-point cover under its stated singleton and span conditions.
I have no proof that some choice in a first failure satisfies them.

These are structural arguments. No finite-order computation, new
Lean declaration or numerical Ramsey input is used. The graph
transfer depends on [Guard §1](../../JointRepair/Guard.md),
[README §§1–2](README.md) and [Parity](Parity.md).
