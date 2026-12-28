# Two anchor deletions can be necessary and sufficient

**One deletion does not always suffice.** There are genuine signed
hosts at arbitrarily large safe caps for which the minimum size of
a bipartite outside top transversal is $2m$ on **all four orientations**, and the minimum
is **still $2m$ after any one anchor deletion**, on every orientation.
This rules out the specified seven sites even when all five other
rows are free. It also disproves the assertion without the minimum-size
hypothesis. There is no independent outside transversal in any of
the original orientations. On this family **two deletions suffice**,
one in each anchor, on any orientation (§6).

The key change to the [published example](../../Components/Obstruction.md)
is in how a label $q$ is forced. We use tops projecting to $q$ together
with one of five sets arranged on an odd cycle. Missing $q$ would
require meeting all five. Two separate cycles let these witnesses
survive the release of almost any contact. The only possible exception
costs the released label itself.

There is a complementary positive result in §7. Even under the same
four original minima, an isolated contact can give a full star repair
while the edit **loses both** a private top and a joint near hit.
Thus the original minima alone do not decide the edited problem.

The refreshed base was `research/ramsey-relative-recurrence` at
`abf2f98c4966e44b27619648dad3607abbbc4330`, identical to the supplied
reference (zero commits and zero files changed). Work is confined to
`RamseyRelative/Parallel/01-release/` on `research/rr-01-release`.
The arguments below are mathematical proofs. The separate finite
controls in §8 are supplementary.

## 1. All site tests, including the ones changed by an edit

Use the [alternating boundary](../../Alternating/Split.md) on the
terminal set $F$ of size $N$. In the ambient K₄-free host a bare
edge belongs to no triangle. A safe set has no bare edge or triangle.
Each signed side keeps the bare edges and its own marked edges.
The signing splits every surviving triangle, so independence on
either side implies ambient safety. Write $C=b+1$, $m=b-2$, $C\ge4$.
Delete the old root $v_0$, its sole bare neighbour $p$ and the four
alternating link vertices to obtain $P$. Fix one sign, write $J$ for
its induced graph on $P$, and take one shore's rows $A,A'$.
Then $\alpha(J)\le b$, both rows hit all tops and together they hit
every near set, by the original safe insertions. Tops, near sets and
lower traces are independent sets of $J$ of sizes $b,b-1,m$.
Write $B=A\cup A'$ and $Z=P-B$. In particular $\alpha(J[Z])\le m$.
All trace tests below use just the chosen sign.

Use the [direct graph](../../Private/Seven.md) with sites in order
$x,y,z,u,v,w,t$, rows $X,Y,X',U,V,W,T$ and edges
$$
xy,\ yz,\ xv,\ zv,\ yt,\ uv,\ vw,\ wt,\ tu .
$$
Rows must be independent in $J$, and disjoint on each site edge.
These are exactly the triangle conditions. For any independent
site set $S$ the largest independent set using precisely these sites
has size
$$
 |S|+\alpha\left(J\left[P-\bigcup_{s\in S}\operatorname{row}(s)\right]\right).
$$
The transposition $x\leftrightarrow z$ is an automorphism fixing
every other site, so it suffices to edit the first endpoint, considering
each original row as the one to edit.

**Capacity invariant.** A site's row together with its neighbours
among the sites forms an independent set by the triangle conditions. At $y$
these neighbours are $x,z,t$, and at $v$ they are $x,z,u,w$. Hence
$$
 |Y|\le m,\qquad |V|\le m-1,\qquad |Y\cup V|\le 2m-1.
$$
The nonedge $yv$ forces $Y\cup V$ to hit all tops. It induces a
bipartite graph, even with overlap, and lies outside $X\cup X'$.
This uses no old guarantee about the edited rows.

**Exact sensitivity.** Put $X=A-\{r\}$, $X'=A'$ with $r\in A-A'$,
and $K=U\cup W$. Define
$$
 \mathcal P_r=\{I\text{ top}: I\cap A=\{r\}\},\qquad
 \mathcal H_r=\{I\text{ near}: I\cap B=\{r\}\}.
$$
Besides the triangle conditions the following list is necessary and
sufficient. Multiple unions in one entry are separate hitting tests.

| Trace family | Required hits | Sites |
| --- | --- | --- |
| All tops | $K,\ Y\cup U,\ Y\cup W,\ Y\cup V,\ V\cup T$ | $uw,yu,yw,yv,vt$ |
| $\mathcal P_r$ | Each of $U,W,T$ | $xu,xw,xt$ |
| All near sets | $K\cup X,\ K\cup A',\ K\cup Y$ | $xuw,zuw,yuw$ |
| $\mathcal H_r$ | Each of $U,W,T$ | $xzu,xzw,xzt$ |
| Lower traces in $Z$ | $K$ | $xzuw$ |
| $\{r\}\cup I$ for independent $I\subseteq Z-N_J(r)$ of size $m-1$ | $K$ | $xzuw$ |

Indeed the other independent pairs $xz,zu,zw,zt$ pass by $A'$.
The three triples using both anchors have exactly the residual
family $\mathcal H_r$. For $xuw$ the change from $A$ to $X$ also
exposes **all** near sets meeting $A$ only at $r$, including ones
meeting $A'$. The sole four-set is $xzuw$, and its outside region
is $Z\cup\{r\}$. There is no larger independent site set. Empty
and singleton sets pass by $\alpha(J)\le b$. On the triangle side
only $Y,V$ gain permission to use $r$. Nothing requires the edited
anchor itself to hit a private top.

For $r\in A\cap A'$ the outside region is unchanged, and restoring
the membership preserves disjointness because $Y,V$ already avoid
$A'$. It can only improve the cap tests. With zero edits the two
private families and the new lower family are omitted and $X=A$.
These observations cover both anchor orders and all allowed edits.

## 2. How much can one common contact release?

Assume an outside top transversal exists. Write
$\rho=\alpha(J[B])$, $\delta=b-\rho\ge1$, and let $D_B$ be the
intersection of the maximum independent sets in $B$. By
[Gadget §§1–2](../../Components/Gadget.md), since $J[B]$ is bipartite,
there is an unmatched set $M\subseteq D_B$ of size $2\rho-|B|$.
For every independent trace $I$ of size $b-j$ with $H=I\cap Z$,
$$
 |M\cap N_J(H)|\le |M-I|\le |H|+j-\delta .
$$
In fact the second inequality is the matching loss applied to
$I\cap B$. If $|H|+j=\delta$, the whole of $D_B$ lies in $I$.

In particular a singleton top projection gives $\delta=1$. Under
the simultaneous absence of independent outside transversals, each
link vertex has a shared chosen contact on its missing cross pair
on **each** sign. Otherwise its row would be an independent outside
transversal for the opposite shore, by disjointness on the retained
matching. Such contacts are marked. Its ambient neighbourhood is
safe by K₄-freeness, so after the three boundary neighbours and at
least one opposite marked contact, each row has size at most $b-3$.
Writing $o=|A\cap A'|$ gives $|M|\ge4+o$ when $\delta=1$.
Thus at least four unmatched points are exclusive to one anchor
or the other. Any one of them, released from its own row and put
in $Y\cup V$, hits **all** tops with singleton projections at once.
More generally a trace avoiding the chosen $r\in M$ must have
$|H|+j\ge\delta+1$. These statements concern coverage only.

If $r\in A-A'$ is isolated in $J[B]$, then $N_J[r]\subseteq
Z\cup\{r\}$ hits all tops by maximality, and $N_J(r)$ is independent
in $Z$. Thus the star has at most $m+1$ points, less than $2m$ for
$m\ge 2$. Section 7 completes the remaining rows in a genuine class.
The next construction avoids both mechanisms. It has no isolated
contact in $B$ and even its **smallest** top projections grow with
the parameter.

## 3. Constructing the counterexample

Take a sufficiently large even integer $h$ and put
$$
 n=h^{20},\quad s=h^4,\quad t=h^{18},\quad a=h^3,\quad
 b=n+s,\quad C=b+1 .
$$
Here $a$ is a packet size, and $a_0,a_1$ below are link vertices.
The parameter $t$ in the construction bounds group size and is
unrelated to the site named $t$.
Take $F$ to be the whole host. Use the root $v_0$, bare edge $v_0p$
and two shores of two vertices each from
[Example §1](../../Bipartite/Example.md). On shore $d$ the spokes
have sign $d$, and a cross edge between indices $i,j$ has sign
$1\mathbin{\oplus}i\mathbin{\oplus}j$. There are no other neighbours
of $v_0,p$. The rest of the vertices are $P$. Except for the signed
cores explicitly imported below, all subsequent edges are bare.
Unspecified edges are absent until §4.

### 3.1 A cycle, two large classes and targets

Let $Q$ be a cycle on $0,\ldots,2s-1$ in cyclic order. Create two
independent classes $X_+,X_-$ of $n$ points each, with no edges to
$Q$. In each class designate four distinct points, one for each link
vertex, and attach each to just its own vertex. Put
$\mathcal X=Q\cup X_+\cup X_-$. The signs in the subscripts here
are only names for classes. The induced graph on $\mathcal X$ will
be bipartite, with edges off $Q$ allowed only across the two classes.

Give each of the following targets its own class, as in
[Obstruction §2](../../Components/Obstruction.md).

* In each $X_\pm$ partition the nondesignated points into $O(h^2)$
  groups of size at most $t$. For each group $D$ of size $l$ make a
  balanced binary tree with leaves $D$. At each internal node put
  two fresh adjacent vertices in the class. Join one to every
  leaf under the left child and the other to every leaf under
  the right child. Add $b-l$ fillers.
* Within each $X_\pm$ pair the two designated points of one shore
  bijectively with the two of the other shore. Each resulting pair
  $D$ is a target. Its class comprises $b-2$ fillers with no tree.
* In each target class give each link vertex its own distinct
  filler as a neighbour. Assign all class members, fillers first and
  then tree endpoints with mates consecutive, cyclically to
  $j=0,\ldots,s-1$. Give an assigned vertex the four neighbours
  $$
      2j+\{0,3,8,11\}\pmod {2s}
  $$
  in $Q$. These are independent, and consecutive assignments
  are disjoint. Every $q\in Q$ sees at least $\lfloor(b-t)/s\rfloor$
  fillers of each class.

If $k\ge1$ leaves are selected, exactly $k-1$ tree pairs lose
both ends to those leaves. These are the branching nodes of the
subtree on the selected leaves after suppressing unary nodes.
Thus the class and its target contribute at most
$(b-l)+(l-1)-(k-1)+k=b$ to a safe set. At zero leaves the bound is
$b-1$. For a designated pair equality at $b$ requires both points.
In both types each omitted filler reduces the applicable bound by one.

### 3.2 Two choices of fillers and two copies of the core

Make the following construction separately for **each** shore,
calling its vertices $a_0,a_1$ and the opposite ones $c_0,c_1$.
Use two independent filler classes $S_0,S_1$, with each point of
$S_i$ joined just to $a_i$. Their common size $f$ is specified
below. All the other vertices made for this shore form one small
class $G_a$.

Inside $G_a$ take two disjoint 40-point cores $C_0,C_1$ of this
shore, with the exact internal edges, link contacts and signing in
[Example §§1–2](../../Bipartite/Example.md). We use these facts.

* A core contributes at most 32 points to a safe set. At 32 it
  rules out both $c_j$ by triangles, and at 31 at least one.
* In either sign the 24 guards and the eight $h$-vertices of that
  sign give an independent 32-set in the union of the two $a_i$
  rows. Every core point sees exactly one $a_i$ and at most one
  $c_j$ in the host.

For clarity, the first bound counts eight bare matching slots and
24 guards. With at most one missing slot or guard the guard triangles
force all occupied slots to the same state, as proved in Example §2.
The two same-state pairs in columns 0 and 1 forbid the two $c_j$,
and a single missing slot can spoil at most one pair.

Let $E_a$ be the exterior labels **outside** $Q,G_a,S_0,S_1$ seeing
either $a_i$. These are the designated points for this shore, the
attached fillers of the target classes (one per $a_i$ in each),
and the points of the opposite cores seeing this shore. Each sees
just one of $a_0,a_1$ and $|E_a|=O(h^2)$. This definition is
nonrecursive. No further link contacts outside the respective
$G_a$ are made in the remaining construction for either shore.

### 3.3 Packets and pairs in the small class

Use an index graph $D_0\sqcup D_1$ of two disjoint five-cycles.
For each index $i$ make an independent packet $P_i$ of $a$ points
in $G_a$. Join packets completely for adjacent indices and make no
other edges between packets. Assign every index of $D_d$ to $C_d$.
Packets have no link contacts.

A **slot** is a fresh adjacent pair in $G_a$. Its endpoints are
joined one each to $a_0,a_1$. Their other neighbours are specified
by the following list. All slots are distinct.

1. For every nonedge of $Q$ on distinct points make one slot,
   with one endpoint seeing each respective point.
2. For every nonedge of the index graph on distinct indices $i,j$,
   **including all cross-cycle pairs**, make $a$ slots. One endpoint
   sees the whole of $P_i$, the other the whole of $P_j$. In half
   the slots the first endpoint is on $a_0$, in half on $a_1$.
3. For each $i\in D_d$ and each $e\in C_{1-d}\cup E_a$, make two
   slots. One endpoint sees all of $P_i$, the other sees $e$.
   Attach the endpoint seeing $e$ to the $a_j$ **missed** by $e$.

Write $p_a$ for the number of slots, so
$$
 p_a=s(2s-3)+35a+20(40+|E_a|),\qquad
 f=b-1-a-32-p_a=n+o(n).
$$
This completes the prescription. The factor 35 counts the nonedges
of the two five-cycles together.

**Triangles and marking.** At every slot the two ends have disjoint
other neighbourhoods, and the other neighbours at each end are
independent, including in rule 3 by the choice of link vertex.
Thus no slot is in a triangle. The packet graph is triangle-free.
The cycle contacts of tree mates are disjoint, their leaf sets are
disjoint and those leaves see neither the cycle nor the link.
Each filler has at most one link contact. Consequently the only
triangles are the original boundary triangles and those of the
imported cores with their link contacts. They are split, every
declared marked edge is in a triangle and the host is K₄-free
by the same core checks. This also explains why extra edges to
$E_a$ do not alter the old markings.

## 4. Separation and the ambient cap

Apply the proved [Separation lemma](../../Components/Separation.md)
with $P_*=P-Q$ and $\eta=1/1000$. Use as distinct classes $X_+,X_-$,
each target class, and the three classes $S_0,S_1,G_a$
of each shore. For the lemma's sets $D_i,E_i$ use the following
table. External vertices here belong to $P_*$ outside the class.

| Class | $D_i$ | $E_i$ |
| --- | --- | --- |
| $X_\pm$ | whole class | all external vertices |
| Target class | its fillers | external vertices except its target |
| $S_j$ | whole class | external vertices except $G_a\cup E_a$ |
| $G_a$ | empty | empty |

Forbid added edges between a target class and its target, and
between either $S_j$ and **its own** $G_a$. Allow every other
cross-class nonedge with no common neighbour anywhere in the
prescribed host. In particular the two $S$ classes of a shore
are separate and may get edges between them.

### 4.1 Verification of the hypotheses

* There are $O(h^2)$ classes of size $O(n)$ and $O(h^{22})$
  vertices in $P_*$. Each $G_a$ has $O(h^8)$ vertices. Each
  nonempty $D_i$ has size $n+o(n)$ and at most $2n$.
* In $P_*$ the prescribed maximum degree is $O(t)$, with
  $O(h^{22}\log h)$ edges. Each ordinary leaf has $O(\log h)$
  ancestors in its tree. A tree endpoint sees its mate
  and at most $t$ leaves. The packet edges and the incidences from
  slots to packets total $O(h^6)$ per shore and these packet
  vertices and endpoints have degree $O(h^3)$ in $P_*$. A point
  in a core or $E_a$ gets only constantly many rule 3 contacts.
  In particular at distance one or two in $P_*$ any vertex loses
  only $O(t\log h+h^6)=o(n)$ partners. The tree bound uses that
  leaves see only ancestor endpoints there, and endpoints see
  leaves and their mates.
* Each vertex of $P_*$ sees at most four cycle points. Each cycle
  point sees $O(h^2 n/s+s)=o(n)$ points there by the assignments
  and rule 1. Thus common cycle neighbours cost $o(n)$ partners
  per vertex. Each link vertex has only $O(h^8)$ contacts outside
  its own single large $S_j$. For two sets of size
  $\lceil\eta n\rceil$ on disjoint collections of classes, common
  link neighbours therefore cost $o(n^2)$ pairs. Neither $p$ nor
  $v_0$ has exterior contacts.
* On those same sets the target prohibitions cost $O(nt)$ pairs,
  charging from the target class, and the $S_j,G_a$ prohibitions
  $O(nh^8)$. This leaves more than half the pairs eligible. For
  individual expansion into $X_\pm$ or target fillers, common link
  neighbours cost at most four labels in the destination, and the
  target prohibition costs at most $t$ for an eligible source in
  the list. For $S_j$ every source on its list can use the entire
  class since the only prescribed neighbour there is $a_j$.
  All required lists therefore have at least $n/3$ partners.

Fix one outcome of the lemma. All added edges are bare, and
no triangle or original contact of the boundary changes. We use
the following two conclusions. A set in $P_*$ with no added
edge and size at least $4\lceil\eta n\rceil$ has all but fewer
than $\lceil\eta n\rceil$ points in a single dominant class.
Any $j$ points of its external list, $1\le j\le3\eta n$, exclude
at least $10j$ points of its $D_i$.

### 4.2 Bounding safe sets

Let $I$ be the exterior part of an ambient-safe set. For
$|I|\le b-5$ even all six boundary vertices fit the cap.
Otherwise $I-Q$ is large enough for dominance. A small class
$G_a$ cannot dominate. At most one of $v_0,p$ can occur.

**Bulk class $X_\pm$.** If $j$ points of $I-Q$ lie outside it,
then $|I|\le n-10j+j+s=b-9j$, so $j=0$. Every chosen link
vertex costs a distinct missing designated point. At equality
$|I|=b$ the whole dominant class is used.

**Target class with target $D$.** Let $j$ count the other points
in $I-Q$ excluding $D$ and let $k=|I\cap Q|$. At least $10j$
fillers are lost, as are at least $k\lfloor(b-t)/s\rfloor/4\ge 10k$
via the cycle. These two losses may overlap. By §3.1,
$$
 |I|\le b+j+k-10\max(j,k)\le b-8\max(j,k).
$$
Thus $j=k=0$. Each chosen link vertex costs its own filler.
Equality at $b$ requires some ordinary leaf or both points of a
designated target.

**Filler class $S_i$ of shore $a$.** Let $j$ count the external
points selected on its expansion list and $e=|I\cap E_a|$.
All other exterior points belong to $S_i,G_a,Q$. Write
$k=|I\cap Q|$. The cycle and its slots together contribute at
most the number of those slots plus $k-\binom{k}{2}\le1$
extra point, since selected cycle points are pairwise nonadjacent.
If no packet of $G_a$ is used, the two cores contribute at most
64 and all slots at most one apiece. Thus
$$
 |I|\le f-10j+j+e+p_a+1+64=b-a+32+e-9j<b-5
$$
for large $h$, since $e=O(h^2)$.

Now suppose $\ell\ge1$ packets are represented. Their indices
are independent. Counting packet points and the empty rule 2
slots together gives a net gain at most
$a(\ell-\binom{\ell}{2})\le a$ over one per slot. Fix **one**
represented index in $D_d$, even if both cycles are used. Put
$z=|I\cap C_{1-d}|$ and $\lambda=32-|I\cap C_d|$. The rule 3
slots of the chosen index lose both ends in at least $2(z+e)$
distinct slots. These losses are separate from rules 1 and 2.

If $u$ of $a_0,a_1$ are chosen we can charge $u$ further slots.
Indeed take the chosen index and an **unrepresented** nonadjacent
index. Such an index exists since at most four of the ten indices
are represented and each has seven nonneighbours. Among their
rule 2 slots the ends seeing the represented packet are unavailable.
The remaining ends occur on both anchors, so each chosen anchor
empties a distinct slot outside the previous charges. Hence
$$
\begin{aligned}
 |I| &\le f-10j+j+e+p_a+1+a+32-\lambda+z-2(z+e)-u\\
     &= b-9j-e-z-\lambda-u .
\end{aligned}
$$
At most $\lambda$ opposite link vertices are possible by the
active core bound. Adding all selected boundary vertices therefore
gives at most $b+1$. Equality at exterior size $b$ requires
$k-\binom{k}{2}=1$, in particular at least one cycle point.

This proves the cap for **ambient safety**, including sets using
marked edges. Every independent set of either sign is safe, so
the equality conditions above apply also to its exterior tops.

## 5. The minimum remains $2m$ on every edit

Fix either sign and either shore $a$ as the anchors. All tops below
are constructed **on that sign**, using its own 32-sets. Define
$$
 L_*=\mathcal X\cap Z.
$$
The only $\mathcal X$ contacts to this shore are two designated
points in each bulk class. Thus $L_*$ is bipartite of size
$2s+2(n-2)=2m$. It hits every top by §4.2. The bulk case uses an
entire class, an ordinary target supplies a nondesignated leaf,
a designated pair supplies its member for the other shore, and
either shore's $S_i$ case uses the cycle.

### 5.1 Forcing a cycle label even after a release

For every $q\in Q$ and every index $i\in D_d$ of $G_a$, form a
witness using

* either whole filler class $S_0$ or $S_1$,
* $q$, all of $P_i$, and the signed 32-set in $C_d$,
* one available endpoint of every slot of $G_a$.

The choices exist independently. In rules 1 and 2 at most one
of the two targets of a slot is present. In rule 3 the witness uses
only the core assigned to its packet and has no external exception.
Thus at least one end of each slot is available. No added edge lies
in the witness since $Q$ is outside $P_*$ and $S_j$ to own $G_a$
was protected. Its size is $f+1+a+32+p_a=b$ and the old outside
projection is exactly
$$
                         \{q\}\cup P_i .
$$
In particular $\alpha(J)=b$ and the actual ambient safe cap is
$b+1$, since $v_0$ can be adjoined. These are genuine hosts.

Let $L$ be **any** bipartite top transversal outside the edited
anchors. With no release, omitting $q$ requires $L$ to meet every
packet in a five-cycle, impossible by taking one point from each.
The same argument works with a released $r$ whenever all five
indices of either cycle still admit the indicated witnesses
avoiding $r$. Here is an exhaustive check.

| Location of $r$ | How to avoid $r$ in the witnesses |
| --- | --- |
| $S_j$ | Use $S_{1-j}$ throughout. |
| $C_d$ | Use the other cycle. |
| Endpoint of a slot | Use its mate, subject to the rule below. |
| Elsewhere in $B$ | The witness never used it. |

For a slot endpoint $r$, inspect **its mate's** prescribed contact
apart from the anchor and $r$.

* A cycle label $q_0$ excludes only the single choice $q=q_0$.
* A packet excludes its index, leaving the other five-cycle intact.
* A core point can be avoided by using the other core's cycle.
* An external exception never occurs in a witness.

Thus $Q-L$ has at most one point. If a point is missing, the
release was a rule 1 endpoint, and **$r\in L$**. Otherwise $L$
would have been entirely outside the old anchors, where all of
$Q$ was forced. This is the reason an exceptional $q$ saves no
place.

### 5.2 The other compulsory labels

The cycle with at most one vertex deleted remains connected,
with its inherited parity classes. Each vertex of a target class sees
two points of each parity before the deletion, so it still sees
both colours. Including it in $L$ would contradict bipartiteness.
This excludes *every* vertex of each target class, even a released filler.

For every ordinary leaf take it with all fillers and one available
endpoint per tree pair in its class. This is a top of size $b$.
For a designated pair take both points with all fillers of its class,
again a top. No added edge interferes because the targets were
protected. Thus every nondesignated point is forced, and each of
the four disjoint designated pairs must contribute at least one
label. A released designated point may substitute for its partner
but cannot remove this requirement. In particular
$$
 \left| L\cap(X_+\cup X_-)\right| \ge 2(n-4)+4=2n-4 .
$$

The $2s$ points of $Q$, counting the compulsory rule 1 endpoint
in place of a possible omission, are distinct from these bulk
labels. We conclude
$$
 |L|\ge 2s+2n-4=2m .
$$
The old $L_*$ remains available, proving equality for every edit.
Independent outside sets originally have size at most $m$, so
the simultaneous absence assumption is satisfied automatically.
The invariant of §1 now contradicts the existence of a repair.
This contradiction already uses $yv$ and the two independent
site neighbourhoods, so allowing arbitrary overlaps elsewhere or
dropping both old anchor guarantees cannot help.

## 6. The structure of the anchors and the cost of two edits

This construction has no isolated label in $J[B]$. Each $S_j$
point has an added neighbour in $S_{1-j}$ by singleton expansion.
Each slot endpoint sees its mate. Each core label belonging to $B$
and each external contact in $B$ sees the opposite-anchor endpoint
of a rule 3 slot, by taking an index assigned to the other core if
necessary. These edges are bare.

Moreover $\alpha(J[S_0\cup S_1])=f$. Both sides of an independent
selection cannot have at least $\lceil\eta n\rceil$ points, and
any smaller nonempty side costs at least ten times its size on
the other side by expansion. Since packets and $Q$ miss $B$,
$$
 \alpha(J[B])\le f+p_a+64+|E_a|=b-a+31+|E_a|.
$$
Thus $\delta\ge a-31-O(h^2)$ grows. Even a release from the
common intersection $D_B$ cannot dispense with more than one
label of $Q$, and must take that label's place if it does. The
simultaneous obstruction in §5 uses neither singleton projections
nor an independence transfer between signs.

### The exact cost is two

Keep all nine edges and allow two erasures for this subsection.
For either sign, each independent trace of size $b-d$, $0\le d\le2$,
misses at most $d$ fillers in its dominant class. Count the whole
class as fillers for $X_\pm$ and $S_i$. Indeed §4.2 forces $j=0$
in the external-point counts there, and no cycle points in the
target case. The bulk and target bounds then decrease by one
per missing filler. In the $S_i$ case replace $f-10j$ in the
displayed estimate by the actual number of selected fillers.
With $j=0$ the same conclusion follows.

Fix the anchor shore $a$. Choose an independent row $L$ taking
one filler from each possible dominant class. Use nondesignated
points in $X_\pm$ and avoid link-attached fillers in target classes.
The only two labels of $L$ in $B$ are then $r_i\in S_i$ of
shore $a$, $i=0,1$. Choose a disjoint independent row $K$ taking
three more fillers per possible dominant class. These choices
exist greedily. The pools have $n+o(n)$ members each and no
prescribed edges between prospective choices. The added degree
bound $O(h^3)$ times $O(h^2)$ previous choices excludes $o(n)$
members. Thus $L$ meets all tops and $K$ hits all three ranks.

Erase $r_i$ at $a_i$. The edited rows retain their individual top
and joint near hits. Indeed any top or near set containing $r_i$
must be dominated by its own $S_i$. For any other dominant class
$r_i$ would count as an external point on the expansion list,
which is impossible. In particular it is neither a target nor
an exception for the other shore. The trace thus has at least
$f-1$ contacts to $a_i$ before erasure.

Use $Y=V=L$, $U=W=K$, $T=\varnothing$. These rows are independent
and disjoint across every site edge. The two edited anchors
handle all pairs involving an anchor and all triples containing
both. The other pairs meet all tops via $L$ or $K$, and the
remaining triples and the four-set pass via $K$. Together with
§5 this gives exact cost two in this family.

## 7. A star repair that loses both anchor guarantees

**Sufficient condition.** Suppose $r\in A-A'$ is isolated in $J[B]$.
Suppose an independent $K$ avoiding $r$ hits every lower trace,
and an independent $T$ disjoint from $K\cup N_J[r]$ hits every
near set. Then delete $r$ from $A$ and use the following rows in
site order $x,y,z,u,v,w,t$.
$$
 A-\{r\},\quad N_J(r),\quad A',\quad K,\quad \{r\},\quad K,\quad T .
$$
All site edges have disjoint rows, and all rows are independent.
The pair $yv$ passes by maximality of tops. All other required
top and near hits in §1 hold because $K$ hits every set at all
three ranks and $T$ at the two highest, by taking subsets.
This includes $xt,xzt$ even if both private families occur.
Both types of lower trace are hit by $K$. This is a construction
on $J$ and uses no post-edit safety assertion.

**An infinite family with exact cost one.** Here we start over from
[Obstruction §§2–5](../../Components/Obstruction.md), with its
original **path**, its single path-forcing class per shore, and
its original target classes. Keep its parameters $n,s,t,b,C$.
Choose a path-forcing filler $r$ attached to $a_0$ of one shore
and a nondesignated point $d$ of $X_+$. Modify that prescription
before applying Separation as follows.

* Add a class of $b-2$ fillers with target $\{r,d\}$, with no
  tree. Give its members the usual cyclic pairs of path contacts
  of Obstruction §2. Attach three distinct fillers to $a_1,c_0,c_1$,
  respectively. None is attached to $a_0$.
* Exclude added edges from the class to its two targets, exclude
  $rd$, and exclude all added edges from $r$ to the exterior
  contacts of $a_0,a_1$ in the host. As for a designated target,
  its expansion list omits its own two targets and its expansion
  destination consists of all its fillers.

These prescriptions introduce no triangle. The hypotheses of
Separation persist. The new class has $n+o(n)$ fillers, bounded
prescribed degree per member and the same path load estimate.
The two targets are exempt from expansion into this class. In
the reverse direction a source there loses only one target in
each affected destination. The $r$ exclusions within its own
class were already automatic. Outside that class only $O(h^2)$
labels touch its shore, and every source other than $r$ loses at
most one further partner to this exclusion. Hence all the original
individual and large-set eligibility estimates still hold, with
the same estimates for the new class. Now $r$ is isolated in
$J[B]$ on either sign of its shore.

For any old dominant class the proof of Obstruction §4 still
applies, since the new fillers are ordinary external sources
there. If the new class dominates, the $j$ external points off
the path other than the two targets and the $k$ path points
cost at least $10\max(j,k)$ fillers by the same estimates.
Thus an exterior safe set of size above $b-5$ has $j=k=0$.
The class with its targets has size $b$. Each chosen link vertex
costs a different point, with $a_0$ now costing $r$. This proves
the old cap. At exterior equality with the new class dominant,
$d$ is present. Thus the old bipartite transversal still hits
every top for either shore.
All old forcing witnesses persist. Thus the four original
minima are still $2m$ and zero edits cannot work.

Take the $a$ shore and either sign. The new class together with
$r,d$ is a top meeting $A$ only at $r$. Remove its $a_1$ filler
to get a near set meeting $B$ only at $r$. Removing one more
ordinary filler gives a newly exposed lower trace through $r$.
Consequently the stated losses and the new four-site test are
all genuine.

It remains to **produce** $K,T$. An independent exterior set of
size $b-j$ for $j=0,1,2$ misses at most $j$ fillers of its
dominant class, counting whole bulk classes as fillers. This is
[Obstruction §4](../../Components/Obstruction.md) for old classes
and follows immediately from the size $b$ union for the new one.
Choose three fillers per class for $K$, and then two other fillers
per class for $T$, making each row independent and both disjoint
from $N_J[r]$. In the bulk classes use nondesignated points.
Each pool has $n+o(n)$ choices. Among the pools there are no
prescribed edges between prospective choices, since tree endpoints
and the path are not chosen. Added degrees are $O(h^3)$, including
at $r$, and $O(h^2)$ previous choices exclude only $O(h^5)=o(n)$
points. The choices therefore exist greedily. The three and two
points respectively hit every lower and every near trace, proving
the sufficient condition. This completes all seven rows at order
$N+1$ with $J$ induced, even though $X$ fails both old tests.

## 8. Scope and finite controls

The negative result resolves the universal one-deletion question,
including its restriction to the largest possible original minima.
Whether two deletions always suffice in general remains open here,
as does the separate question restricted to strictly smaller minima.
The obstruction concerns this particular site graph and these
permitted edits. The probabilistic input is the existence lemma in [Separation](../../Components/Separation.md).
There is no numerical endpoint or Lean dependency.

Run from the repository root with Python 3.10+ and assertions enabled.

```sh
python3 -B RamseyRelative/Parallel/01-release/check.py
```

[check.py](check.py) enumerates the 128 site masks, then compares
the table in §1 to all independent site sets for the possible
trace-hit masks and membership of $r$ consistent with the old
anchor tests. It also enumerates the high matching and guard
choices in a core. Its separate local test uses $2s=24$, $a=2$,
four external exceptions and two filler-side representatives.
It tests the cyclic assignments after every single loss, the
independent packet-index selections, and the availability of
one intact five-cycle of witnesses as a function of $q$, the sign
and the released label. For a fixed $q,i$ with a prescribed core
selection, a slot contact is compulsory exactly when its mate
is forbidden. The local test counts a lost $q$ when neither
five-cycle retains all five witnesses avoiding the release.
These are checks of local combinatorics only. The small inputs
are not an instantiation of the asymptotic host or its safe cap.

Actual output with Python 3.12.16 follows.

```text
rank b-0: xz xu xw xt yu yv yw zu zw zt uw vt
rank b-1: xzu xzw xzt xuw yuw zuw
rank b-2: xzuw
site masks: 128 independent: 27 trace tests: 576
core selections passing guard test at 32,31: 2 64
cycle contact tests: 288
local slots: 1202 sign/release cases: 4948 losing zero/one cycle labels: 3940 1008
```
