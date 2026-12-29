# 38 · Further restrictions from the two deleted links

**Weak-edge follow-up.** [Weak.md](Weak.md) gives degree-sum bounds at
both six-point link shapes. At the lower bare-degree bound it forces two
specified pairs to have large residual links by smaller-cap induction.
Two degree-six endpoints require four separate crossing tests, including
an intrinsic over-cap witness after each prescribed erasure. The full
weak-edge exclusion remains open.

This supplement to [report 38](../README.md) can be read independently.
Sections 1–2 give the conventions and the transition from single to
pair failure. The main additional tests are the induced four-cycle and
odd-cycle results in §3, the intrinsic trace list and degree constraints
in §4, and the failure of bare perfect matching in [Tight §2](Tight.md).
The construction here distinguishes two choices of pair on one host.
The [earlier circulant](../Examples.md) separately blocks pairs everywhere.

**Paper results.** Work in a finite simple $K_4$-free graph $G$ of safe cap
$C$. Mark an edge if it lies in a triangle, call every other edge bare,
and forbid bare edges and triangles in safe sets. Write $S(G)$ for their
maximum size. Call an edge **weak** if it lies in exactly one triangle.
Write $m(x)$ for the number of marked neighbours of $x$ and $L_x$ for
their induced graph. Every full neighbourhood is safe. Its edges have
the centre as witness and it contains no triangle.

Here are three consequences for a first failure with the fewest marked
edges. The local conclusions actually need only minimality at fixed order
and cap, provided the graph has a triangle.

* **A link that becomes bipartite on deleting one neighbour.** If $xy$
  is marked and $L_x-y$ is bipartite, then $x$ has a bare neighbour.
  Each bipartition forces intrinsic maxima and a near as in §3.
  If $xy$ has exactly two common neighbours separated by this bipartition,
  then either $xy$ lies on an **induced four-cycle** or $m(y)\ge11$.
  In particular this applies on every spoke of an odd-cycle link.
  For such a link of length $\ell$, all $\ell$ neighbours have marked
  degree at least six and at least $\lceil\ell/2\rceil$ have marked
  degree at least seven.
* **A weak edge $uv$ with third vertex $w$.** All three marked degrees
  are at least six. If either endpoint has marked degree six, then
  $m(w)\ge7$. There is a set of size $C+1$ with no bare edge and
  exactly the triangle $uvw$. Off its $C-2$ other points, at most two
  outsiders can return individually. Section 4 gives the complete
  intrinsic top and near list through these points for $G-u-v$.
* **Simultaneous failure has more witnesses than individual failure.**
  The tests in §§2–3 apply to every pair meeting a triangle, including
  nonadjacent pairs. [Expansion and equality](Tight.md) gives the
  matching and equality rules for the resulting missed maxima. In
  particular all omitted points of a deleted vertex's neighbourhood
  can be matched to contacts in the maximum *outside that neighbourhood*.

[Construction](Construction.md) shows a limit. Any prescribed $K_4$-free
graph can occur as an induced subgraph on which **all** one- and two-site
choices fail simultaneously, even allowing arbitrary independent rows in
the entire remainder. Another pair works in that very host. The example
does not have marked minimality. The universal first-failure exchange
remains open.

## 1. Exact test with intrinsic markings

Use $M_i(0)=0$, $M_3(C)=R(3,C+1)-1$ and $M_4(C)$ as in
[Target and induction](../../../README.md#target-and-induction).
At a first failing $C$, restrict to $n=M_3(C)+1$ and minimize the
number of marked edges over **all** capped $K_4$-free graphs there.
An induced subgraph's intrinsically safe sets stay safe in the larger
graph. Thus restriction works and any induced cap $b<C$ gives order
at most $M_3(b)$. No correspondence of sets across that comparison is
assumed. A full good signing would give a triangle-free side at cap $C$,
so this host is noncolourable. We do not run a deletion walk.

Fix $D$ and put $H=G-D$. Write $\mathcal F_j$ for **all** intrinsically
safe $j$-sets of $H$, with $\mathcal F_0=\{\varnothing\}$. A top has
size $C$, a near size $C-1$. Form these families by starting with the
$G$-safe subsets off $D$ and discarding every set containing an edge $pq$
with
$$
 \varnothing\ne N_G(p)\cap N_G(q)\subseteq D.
$$
This is exactly the change of markings. For $U\subseteq V(H)$ put
$r(U)=\max\{|T|: T\subseteq U,\ T\text{ safe in }H\}$, using **fixed
$H$ markings** even on a smaller domain. In general $S(H[U])\le r(U)$.

Install new sites indexed by $D$ with graph $J$ and rows $A_i\subseteq V(H)$,
keeping $H$ induced. Every new edge is bare exactly when $J$ is
triangle-free, each row is independent in the **whole graph** $H$, and
$A_i\cap A_j=\varnothing$ on every edge $ij$ of $J$. These are the
three possible types of new triangle. In particular no old edge regains
a witness, all surviving triangles are old and the output is $K_4$-free.
If $D$ meets a triangle, the number of marked edges strictly drops,
already from the two lost edges at a deleted triangle vertex.

The exact output cap condition is
$$
 |I|+r\left(V(H)\setminus\bigcup_{i\in I}A_i\right)\le C
       \quad\text{for every independent } I\subseteq V(J).       \tag{1}
$$
Indeed the old part of a safe set with site part $I$ is precisely an
$H$-safe set off those rows. This proves both directions. In particular
write $\mathcal R$ for the independent sets of $H$ hitting every top.

* One site works exactly when $\mathcal R\ne\varnothing$. In a minimum
  host $G-x$ is therefore **blocked** for every $x$ on a triangle.
  Every independent row there misses a safe $C$-set.
* Two sites require $A,B\in\mathcal R$. For a new edge require disjointness.
  For a new nonedge require $A\cup B$ to hit every near. Either option
  suffices, whatever the old adjacency. Repetitions are allowed. Thus
  failure for a fixed pair means either there is no row or every pair
  of rows intersects and jointly misses a near, including two copies
  of any one row. In the latter case every one-row extension is blocked
  by the one-site rule applied again.
* For any batch, append an independent row and choose its neighbours
  among earlier sites as any independent set whose individual rows
  avoid the new row. Reject a prefix failing (1). All its markings
  persist, so this recurrence is exact. One way to evaluate $r$ keeps
  the inclusion-minimal forbidden sets (bare pairs and triangles at the
  start). Excluding a point drops the constraints containing it.
  Including it deletes it from every constraint and adds one to the
  recursive value. An empty constraint gives $-\infty$, an empty domain
  without conflict gives zero. Take the larger value. Restrict to a
  domain by excluding its complement. In particular including a point
  can leave **two-point** constraints from triangles.

Compare [36 §3](../../36-synthesis/README.md#3-composing-actual-restorations)
and [32 §§1,5](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md).
There the old graph is a triangle-free side with ordinary independent
sets. On an existing signed walk the ambient marks remain frozen. Using
that rank or inherited safe sets in (1) would change this problem.

## 2. The two old returns

Let $D=\{u,v\}$. For $x=u,v$ let $B_x$ consist of the original bare
neighbours in $H$, let $M_x=V(L_x)\cap V(H)$, and put
$$
 E_x=\{pq\in E(H[M_x]):N_H(p)\cap N_H(q)\ne\varnothing\}.
$$
For an intrinsic trace $T$ set $\epsilon_x(T)=1$ if $T$ misses $B_x$
and contains no member of $E_x$, and zero otherwise. This is exactly
safety of $T+x$ **in $G$**. Any link edge omitted from $E_x$ is already
bare in $H$ and cannot occur in $T$. For inherited traces one must use
*all* link edges instead. For example in an isolated triangle $xpq$,
the inherited pair $pq$ blocks $x$ but disappears from the intrinsic
family on deleting $x$.

Split each rank into four families by $(\epsilon_u,\epsilon_v)$.

| Family | Tops | Nears |
|---|---|---|
| $00$ | All tops lie here. | Neither returns. |
| $10$ | Empty | Only $u$ returns. |
| $01$ | Empty | Only $v$ returns. |
| $11$ | Empty | The old pair must be bare or be marked with a common neighbour in the trace. |

The last entry follows by trying both returns together. Their only
remaining conflicts are a bare $uv$ or a triangle using $uv$. In
particular $11$ is empty on nears for nonadjacent $u,v$.

**Rows from the links.** Take $A_x=B_x\cup P_x$ with $P_x$ independent
in $H[M_x]$ and meeting every edge of $E_x$. The bare part has no edges
to the rest of this row. Every trace missing it permits the return of
$x$, so $A_x\in\mathcal R$. To test such a $P_x$, forbid simultaneous
selection on each link edge and simultaneous omission on each edge of
$E_x$. A single deletion has the identical test with $D=\{x\}$. In
particular a bipartite marked link permits a single replacement.
These cover tests are sufficient. They need not find all rows in (1).

The following restrictions hold simultaneously in a minimum host.

1. For nonadjacent $u,v$ meeting a triangle (at least one of them on
   one), the two cover systems cannot both be feasible. Otherwise leave
   the sites nonadjacent, as a missed near would be $11$. In particular
   for a common edge $pq$ of the two links the additional loss from
   the single-deletion test at $u$ occurs exactly when
   $N_G(p)\cap N_G(q)=\{u,v\}$. All such edges lose their demand on
   **both** links while retaining their independence constraint. No
   other demand changes. Thus two vertices whose single systems both
   become feasible after these losses cannot coexist in this position.
   For instance two pentagon links sharing such an edge would work.
   On each remaining four-edge path select the second and fourth
   vertices in path order.
2. For marked $uv$, put $W=N_G(u)\cap N_G(v)$. Two covers as above
   have projections $X=P_u\cap W$, $Y=P_v\cap W$. Necessarily
   $$X\cap Y\ne\varnothing,\qquad W\setminus(X\cup Y)\ne\varnothing.$$
   Otherwise join disjoint rows (their intersection lies in $W$) or
   leave the sites nonadjacent (a missed $11$ near must meet $W$).
   If one residual link is bipartite and the other admits a cover,
   using both shores in turn forces **all four** cells of the two
   projections in $W$ to be nonempty. Thus $|W|\ge4$. For $|W|=2$
   without a bipartiteness assumption, two nonempty cover families
   must project to the same fixed singleton throughout.
3. For a weak $uv$ even one such cover at $u$ would work already at
   $G-u$. Indeed $v$ is a leaf of $L_u$ with sole neighbour $w$.
   Put it opposite $w$ in the selection. No surviving edge of
   $L_u-v$ loses a witness on deleting $v$ since that would give a
   $K_4$ with $u$. This explains the limit of the plain cover test
   here. Section 4 uses the actual ranks instead.

**Transferring single failure.** For any $A\in\mathcal R$ at the pair
take an intrinsic top of $G-u$ missing $A$, assuming $u$ on a triangle.
If it contains $v$, removing $v$ leaves an intrinsic near in $H$
allowing $v$ back. Indeed a pair relying on $v$ would have made a
triangle. Otherwise the top must lose safety in $H$ through an edge
whose sole witness in $G-u$ is $v$. If $A$ avoids $N_G(v)\cap V(H)$,
use $A+v$ as the independent row in $G-u$ to force the latter case.
For adjacent $u,v$ such a lost edge has unique witness $v$ even in
$G$, by $K_4$-freeness. This dichotomy uses the two intrinsic families
separately.

## 3. Using both rows from just one link

Suppose $xy$ is marked and $L_x-y$ has any bipartition $P,Q$.
Use $H=G-x-y$ and $B=B_x$. Both $P+B$ and $Q+B$ hit all tops, where
$+$ denotes disjoint union. This holds regardless of the complexity
of the other link. The following proofs assume all relevant one- and
two-site replacements fail.

**Two kinds of forced traces.**

* $B$ cannot be empty, since then the rows are disjoint. More precisely
  for every split $B=B_0+B_1$ there is a top missing $P+B_0$ or one
  missing $Q+B_1$. In the first case it must meet $B_1$ and in the
  second it must meet $B_0$. In particular each shore alone has a
  missed top meeting $B$. When $B=\{b\}$, replacing $b$ there by $x$
  gives a safe maximum in $G$ because the other shore is independent.
* For **any** independent enlargements of $P+B,Q+B$, there is an
  intrinsic near $T$ avoiding both, by the nonedge test. It is
  anticomplete to $x$, hence $T+x$ is a safe maximum in $G$ with $x$
  isolated there. For every $z\in V(L_x)$, including $y$, $T$ must
  contain a $G$-bare neighbour of $z$ or an edge in its link. Otherwise
  $T+x+z$ works, as $xz$ is marked and $T$ misses $N_G(x)$.
* There are also $11$ nears of a different kind. For either shore,
  say $P$, take **any** independent enlargement of $P+B$ in $H$.
  By single failure a top of $G-x$ misses it. That top must contain
  $y$ since its only possible link obstruction at $x$ uses $y$.
  Removing $y$ gives an intrinsic near by §2. Both individual returns
  work and it meets $W=N_G(x)\cap N_G(y)$ on the other shore.

For clarity, the second bullet needs only pair failure. The last needs
only single failure. The witnesses need not agree.

**A sufficient extension test.** Choose any $z\in V(L_x)$ and put
$U=V(H)\setminus N_G(x)$. On $U\cap N_G(z)$ try to select two
independent sets, the first anticomplete to $P+B$, the second to $Q+B$.
Their union should contain all $G$-bare contacts of $z$ there and cover
every link edge there marked in $H$. Adding them to the respective rows
rules out the second bullet. Indeed a missed intrinsic near lies in $U$
and could take both $x,z$. This works even if $z$ was retained in $H$,
since such a near omits it. The test keeps both choices fixed for *all*
nears.

**Induced four-cycle theorem.** Suppose $W=\{a,b\}$ with $a\in P,b\in Q$.
If no induced four-cycle contains $xy$ and $m(y)\le10$, there is a
replacement using two nonadjacent sites.

To prove this, the exclusive neighbours of $x$ and $y$ (off $x,y,W$)
are anticomplete across the two sets, since any crossing gives such a
cycle. The graph $L_y-x$ is triangle-free on at most nine vertices
and $a,b$ are nonadjacent. It admits a proper three-colouring with
$a,b$ in colours one and two respectively, by the lemma below. Use
$z=y$ in the extension test. Add all exclusive marked neighbours of $y$
in colours one and two to their corresponding rows and all bare
neighbours of $y$ to the first. The latter have no neighbours in the
link of $y$. Proper colouring handles the common points, and only the
independent third colour is left uncovered in the marked part.
This proves the assertion.

**Colouring lemma.** A graph of order at most nine whose triangles all
use one edge $ab$ is three-colourable. Equivalently we can prescribe
distinct colours at two nonadjacent points in a triangle-free graph of
that order by adding their edge.

Take a smallest induced non-three-colourable subgraph. Its minimum
degree is at least three by greedy extension. If it is triangle-free,
choose a point of maximum degree. Outside its closed neighbourhood
there are at most four vertices (a cubic graph cannot have order nine).
Two-colour those, colour the open neighbourhood with the third colour
and use the first at the centre. So both $a,b$ occur. If they have
identical neighbours off the pair, give those common neighbours the
third colour. There are at least two, independent. The remaining
vertices off the pair see neither endpoint and are bipartite. Otherwise
they would form a pentagon, leaving just two common neighbours. Each
pentagon point would need a contact to one of them by minimum degree,
impossible since each covers at most two points.

We can therefore take $z$ outside the pair adjacent to $a$ alone of the
two, interchanging names if needed. Its open neighbourhood is independent
and the exterior of its closed neighbourhood is triangle-free. Unless
the exterior is nonbipartite we finish by the same three-colouring.
The sole remaining case has nine vertices,
$N(z)=\{a,d,e\}$ and an exterior pentagon $R$ containing $b$.
Each of $d,e$ sees exactly two nonconsecutive points of $R$ by minimum
degree and triangle-freeness away from $ab$. The neighbours of $a$ on
$R$ are $b$ and at most two others, those others nonconsecutive.

Up to colour names there are five proper three-colourings of $R$, one
for each possible singleton colour position. Each nonconsecutive pair
is monochromatic in two of them (there are ten such occurrences by
counting the two doubletons in each colouring, and rotation is transitive).
It suffices to colour $R$ so that $a$ can be coloured and the pair seen
by $d$ is monochromatic. Indeed colour $a,e$ first off the pentagon,
then $d$ has at least two choices. If $a,e$ differ, reuse one of their
colours at $d$. If they agree, either choice leaves a colour for $z$.

This suffices immediately if $a$ sees at most two rim points. If it
sees three with at least two nonconsecutive pairs among them, at least
four of the five colourings permit $a$. The two pairs cannot both be
monochromatic at once as they overlap and the pentagon has independence
two. Hence one of the four also makes the pair at $d$ monochromatic.
In the last case $a$ sees $b$ and both its rim neighbours. Colour these
two neighbours first colour and $b$ second colour. The two remaining rim
points are consecutive, so at least one is missed by $d$. Give that
point colour three and the other colour two. Thus $a,d$ can both take
colour three. Colour $e$ and then $z$. This completes the proof.

**Odd-cycle links.** Suppose $L_x$ is an odd cycle of length $\ell$.
Every rim edge is multiply witnessed. If one became bare on deleting
$x$, select alternate interior points on the remaining even-length path,
omitting both ends, and add the bare neighbours of $x$. This gives a
single row. At each spoke $xy$ the two common neighbours are separated
on the residual odd-length path. By §2 the other residual link $L_y-x$
cannot even admit a cover, hence is nonbipartite and $m(y)\ge6$.

If $m(y)=6$, then $L_y-x$ is a pentagon. In $L_y$ the point $x$ sees
two nonadjacent rim points, so duplicates the vertex between them.
Both these rim points $z$ are neighbours of $y$ on $L_x$. Each edge
$yz$ has three witnesses and $L_y-z$ is bipartite. If $m(z)\le6$,
$L_z-y$ would also be bipartite. Indeed a nonbipartite residual would
have to be a pentagon, in which $y$ could not have three independent
neighbours. This contradicts §2 at $yz$. Thus the degree-six neighbours
of $x$ form an independent subset of its odd cycle, proving the bound
in the introduction. In particular the four-cycle theorem and these
conclusions apply whenever $m(x)=5$, since any nonbipartite triangle-free
graph on five vertices is a pentagon.

## 4. An edge in exactly one triangle

Let $uvw$ be the sole triangle on $uv$. Here we use marked minimality
also for auxiliary edits that need not be bare-site exchanges.

### A private witness and its intrinsic traces

Delete just the edge $uv$ and recompute all marks. The marked count
drops, so some set of size $C+1$ is safe after this edit. It contains
no original bare edge and its only original triangle must be $uvw$.
Write this set as $T+\{u,v,w\}$, with $|T|=C-2$. In particular all three
sets made by dropping one triangle vertex are ambient safe maxima.
The classes $T_i=T\cap N_G(i)$ for $i=u,v,w$ are disjoint.

Consider an outsider $s$ for which $T+s$ is safe in $G$. It must see
at least two anchors in $\{u,v,w\}$, since otherwise the other two
could join it and $T$. It sees exactly two by $K_4$-freeness, say $i,j$,
and the third is $k$. The pair cannot be $u,v$. There is at most one
outsider of each type $ij$. Two would be nonadjacent by $K_4$-freeness
and could both join $T+k$. Moreover $s$ needs a neighbour in **each**
of $T_i,T_j$. Indeed $T+i+k+s$ must fail. The edge $si$ is marked via
$j$, $sk$ is absent, and the only possible obstruction is a triangle
$sit$ with $t\in T_i$. Interchange $i,j$ for the other demand.

Put $H=G-u-v$ and call the possible outsiders $p$ of type $uw$ and
$q$ of type $vw$. Then $T$ and $T+w$ stay intrinsically safe. No edge
there can have lost a witness through $u$ or $v$ without giving a second
triangle in the original witness. The entire list through $T$ is as
follows, omitting nonexistent labels.

| Intrinsic set | Condition | Return family |
|---|---|---|
| $T+w$ | Always | $11$ |
| $T+p$ | Every edge from $p$ to $T_u$ retains a witness in $H$ | $01$ |
| $T+q$ | Every edge from $q$ to $T_v$ retains a witness in $H$ | $10$ |
| $T+p+q$ | Both preceding outsider tests pass and ($pq$ is absent or has no common neighbour in $T$) | $00$ |

Indeed only the indicated contacts can lose their witnesses. Each
outsider forms a triangle with $w$ and some point in $T_w$, precluding
a top using $w$. A present $pq$ remains marked via $w$. This proves
the list including the return bits. It is local to this $T$, with no
claim about traces missing some of $T$.

Every outsider therefore has a bare contact or at least two marked
contacts in $T$, including the at most two compatible outsiders. Writing
$b(t)$ for bare degree gives the additional necessary inequality
$$
 2(n-C-1)\le
 \sum_{t\in T}\big(2b(t)+m(t)\big)
       -2|E(G[T])|-\sum_{i=u,v,w}|T_i|.
$$
The subtractions remove internal and anchor contacts, all marked.

**Using the same test on other triangles.** The [incidence equality
test](../Rigidity.md#2-triangle-incidence-equality-and-peeling) in the
parent report forces such witnesses even for some triangles without a
weak edge. For *any* bare-free $(C+1)$-set with sole triangle $uvw$ the
argument above still works, with one extra possible outsider $r$ of
type $uv$. There are now at most three compatible outsiders. In $H$
the extra near $T+r$ survives exactly if all contacts from $r$ to
$T_u\cup T_v$ retain a witness. Both returns fail by the triangles
through these two classes. When this near survives, $T+r+w$ is a top
since $rw$ is absent. The other extra possibilities are $T+r+p$ and
$T+r+q$. Given the individual near tests, each works precisely if the
two outsiders are nonadjacent or their edge remains marked in $H$
and has no common neighbour in $T$. This last marking test matters
because their shared anchor has been deleted.

For instance, if $p,q,r$ survive, form a triangle, and none of its
edges has a common neighbour in $T$, then **every** independent top
hitter meets $T$. Each of the three outsider pairs gives a top through
$T$, with its edge marked by the third outsider. Avoiding $T$ would
require two points of their triangle in one row. This implication
uses the indicated hypotheses, with no assertion they all occur.

### Why degree six is the first possible local shape

Use the following elementary partial signing argument. Sign some marked
edges so every triangle touching one sees both assigned signs. If the
assignment is nonempty, erase the minus edges. Every plus becomes bare,
every touched triangle is destroyed, and the old bare edges persist.
Thus every new safe set was already safe and the marked count drops.
This is impossible. If all touched triangles see both signs except one that sees only
minus signs, the same argument instead forces a
private witness of size $C+1$ with just that triangle.

Work temporarily with the incidence system of marked edges and triangles.
While an edge occurs just once, remove that triangle and its chosen
edge. A partial signing of the remainder with both signs on each
touched triangle extends backwards. Whenever a restored triangle is
already touched, give its removed edge the sign opposite some assigned
edge there. That edge affects no later triangle. Otherwise leave it
unsigned. This also extends a single specified defect without adding
another. In particular every peeled triangle has a private witness,
by assigning only its chosen edge minus at its step. No step can have
two edges occurring only in the same triangle, since signing them
oppositely and extending back would give a descent. Thus no other edge
drops to zero.

In the final incidence system every originally marked vertex retains a
triangle. Its last one could not have been removed, since both spokes
would have occurred just once. The residual link at $x$ has vertices
the retained spokes, and edges the retained triangles through $x$.
It is a triangle-free subgraph of $L_x$ of minimum degree at least two.
No component is bipartite, since signing its spokes by that bipartition
would extend back to a descent. In particular each residual link has
at least five vertices. Two vertices with five residual spokes each
cannot share a retained edge. Their residual links would be pentagons.
Removing the mutual spoke from each leaves paths of length three with
the same two endpoints (the remaining witnesses of the edge). Sign
the path vertices as alternating spokes with opposite signs across the
two paths at the common endpoints, and give the mutual edge either
sign. Every touched residual triangle now sees both signs, impossible.

Peel $uv$ first. Each endpoint loses a spoke, so $m(u),m(v)\ge6$.
The residual link at $w$ lacks the edge $uv$. If it used all original
spokes and $m(w)\le6$, that residual link would be a pentagon or a
pentagon with a vertex duplicated. Indeed a sixth vertex must have
at least two and at most two neighbours on the cycle. Both graphs are
maximal triangle-free (every nonedge has a common neighbour), so could
not lack $uv$. Hence $m(w)\ge6$, and at equality the residual link
is a pentagon with just one original spoke lost.

If $m(u)=6$, its residual link is a pentagon on all original marked
neighbours except $v$, so $uw$ survives. This rules out $m(w)=6$ by
the two-pentagon argument. In fact the original $L_u$ is that pentagon
with the leaf $v$ at $w$. If $m(w)=6$, the lost spoke at $w$ has to
be one of $wu,wv$, since the pentagon is maximal triangle-free. Say
$wv$ was lost. In $L_w$, $v$ sees $u$ and exactly one more rim point.
It sees at most two by independence, and just one would make $wv$
weak along with $uv$ in the same triangle. Hence $wv,wu$ have
multiplicities two and three respectively. These are necessary
conditions, not an existence assertion.

## 5. Handoff to synthesis

Use (1) on the **host** before selecting a walk. At minimum marked
count, first discard any feasible single or pair. For every remaining
marked edge apply the two projection tests of §2 and both orientations
of §3. For a weak edge use §4, retaining each private witness separately.
For example, any pair of nonadjacent new rows must hit $T+w$ jointly
for **each** such witness, even if neither outsider survives. The
[matching and order inequalities](Tight.md) are simultaneous necessary
conditions. They require no signing. The auxiliary incidence argument
allows further edge changes and should be recorded separately from
fixed-remainder pair infeasibility.

**First open implication.** Must a minimum-marked first failure be
free of weak edges? In particular, can the forced $11$ nears through
the private witnesses coexist with blockage of both single deletions
and the failure of (1) at **every** pair touching this triangle, subject
to the order bounds and minimality? The table in §4 controls only
traces containing the displayed $T$. The [example](Construction.md)
prevents inferring a successful pair inside a specified triangle from
the safe cap and local weak edge alone. It leaves the first-failure
question, the general pair approach even without weak edges, and the
Ramsey-relative comparison open. No claim is made about old-pair
edits in a terminal signed side.

## 6. Provenance and replay

The fork is `Drefetr/open-math-agents`. The refreshed
`research/rr-36-synthesis` base is
`382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, exactly the reference,
so there are no intervening changes. Work is confined to
`RamseyRelative/Parallel/38-exchange/Links/` on `research/rr-38-exchange`.
The isolated checkout and the connector copies of the readings agreed
byte for byte. While this investigation was under way the assigned
branch advanced from the base to
`6fe90a19c02612ea619d4f94587a447c5854ffd8`. That report is the parent
of this supplement. Its six files are retained byte for byte, including
the original README and certificate. Its verifier also passed the
[recorded replay](../Examples.md#2-reproduction).
The separate 32 README at `8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088`
has blob `dd0ac409ff30a259affe3d0ff6301f8a8aa98e12` as in 36's ledger.
No overlay or earlier agent branch was merged.

**Finite checks.** Run from the repository root with Bash, GNU timeout
and Python 3.12 (tested on 3.12.16). Limits are ten CPU seconds, 256 MiB
of virtual address space and fifteen seconds elapsed.

~~~bash
(ulimit -t 10 -v 262144 && timeout 15s python3 -B RamseyRelative/Parallel/38-exchange/Links/check.py)
~~~

~~~text
pentagon: 200 proper colourings checked on the nine-point cases
weak: cap 4, inherited extensions [2, 5], intrinsic [2], returns 11
tight: 1024 subsets, cap 5, 57 independent rows with certified misses
groups: 105 vertices, 16 seed deletions including empty, 6400 local subsets
groups: 2800 certified local misses, 32 words per surviving root, pair verified
~~~

[check.py](check.py) has all inputs built in. The pentagon check verifies
an explicit colouring on every edge for each of $8\cdot5\cdot5$
choices of the three contact sets in the last case of §3. The weak-edge
control has precisely the triangles $012,025,035,245$ and their edges.
With $T=\{3,4\}$, deleting $0,1$ makes $35$ bare. The last two checks
recompute triangles and bare edges for [Tight §2](Tight.md) and
[Construction](Construction.md). The disjoint witnesses are given by
the explicit formulas in those proofs. The checker tests every row in
the ten-point case, and in the larger example every local subset of
every block under every seed deletion, all five-bit shore words at each
surviving root, and the damaged block and new edges of the positive
pair. The factorisation across blocks is proved on paper. These are
checks of explicit certificates independent of search choices. No
negative solver output or cutoff is used.

**Kernel status.** No new Lean result is claimed. All general assertions
are paper proofs. No numerical endpoint, existing certificate or
verified import was changed.
