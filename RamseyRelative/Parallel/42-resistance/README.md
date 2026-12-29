# A live family with exact price three for the next vertex

**The two-old-pair conjecture is false, even for the two pentagons of 31.**
For $d=3,g=2$ the pair can be completely reselected and neither
side admits a triple within budget. Here $d$ counts deletions and
$g$ is the number of new vertices available without edits. A gain
of $r$ means a triangle-free extension on $F$ and $r$ new vertices
with independence number at most $C$, allowing the specified edits
within $F$.

**Theorem.** Fix integers $d\ge1$ and $g\ge0$. For all sufficiently large
integers $C$ there is a finite noncolourable $K_4$-free host of exact
safe cap $C$ with these properties.

* Every execution of the adaptive rule deletes the same $d$ mutually
  nonadjacent roots and stops. In **every** good signing of the common
  terminal set $F$, the full link at each deleted root is two pentagons
  meeting in one vertex. Their signs are $01010,10101$ in order from
  that vertex, up to inversion per root. The ten clauses are inconsistent
  and deleting any single clause makes them satisfiable.
* For **each** sign of **each** such signing the maximum gain after at
  most two changes of old unordered pairs is **exactly $g$**. The $g$
  vertices can be added without any edits. All rows and all new edges
  are free in the upper bound on gain. Even arbitrarily many old
  insertions alone cannot increase this gain.
* Two old bare-edge erasures and one insertion give gain $g+1$.
  These edits, the new rows and the unedited $g$-vertex subextension
  are common to all the sides above.

This is a paper construction with an independently replayable finite
switch lemma. In particular the cost of restoring one deletion at
$d=1,g=0$ is also exactly three. At $d=3,g=2$ the three-edit construction
itself gives the unrestricted comparison on all $|F|+3$ vertices.

## 1. Proof plan and local certificate

Mark edges in ambient triangles before the walk. Safety forbids bare
edges and triangles. A side $H$ keeps every surviving bare edge and
the marked edges of its sign. Splitting every surviving triangle makes
$H$ triangle-free, with all independent sets safe. Denote the final old
graph after edits by $K$. We need only consider triangle-free $K$ with
$\alpha(K)\le C$. For a triangle-free new graph $L'$ the rows must
be independent in $K$, disjoint along edges of $L'$, and satisfy
$$
 |I|+\alpha(K-\bigcup_{j\in I}R_j)\le C
 \qquad(I\text{ independent in }L').
$$
These conditions are exact by taking the new part of an independent set
first. Call independent $C$-sets of $K$ tops and independent $(C-1)$-sets
nears. Each row must hit every top. Intersecting rows must jointly hit
every near. We will explicitly find a missed top or a common missed near
if there are too many rows. The positive constructions bound the size
for every choice of new vertices, including the triple and the empty set.

The starting points are [Walk](../36-synthesis/Walk.md),
[31](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/Two.md)
and [32](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md).
We use two private layers sharing the entire marked core. Four changes
to the construction matter.

1. A larger switch tolerates two row edges. A single selector handles
   all roots together, with their markers in one group.
2. Join the $X$ classes of one distinguished switch across layers.
   With insertions alone, a row must miss one of these two sets.
   On that layer we can protect the entire disjoint response.
3. A free choice uses a **pair of labels**. Its repeated use loses to
   the same near, even with damaged contacts.
4. Each private pair of labels belongs to a group on one side where
   dropping both labels of every pair in the group has an exact
   replacement. This blocks the two cross erasures of Walk §5 even
   with additional arbitrary row contacts.

### The switch

The 13-index example of 31 has a hit of its 25 pure tops with the
two edges $\{7,8\}$ and $\{10,11\}$. Use instead the circulant $J$ on
$\mathbb Z/35$ with differences $\pm8,\pm12,\pm14,\pm17$. Put
$$
 X=\{0,1,2,4,5,6,7,11\},\qquad
 Y=\{18,19,21,22,23,24,25,28\},\qquad L_0=Y,\quad L_1=X.
$$
A switch top is a maximum independent set in $J$. It has state $i$
if it misses $L_i$. The two states are called pure. A mixed top meets
both lists. A state is available to $R$ if one of its tops misses $R$.

**Finite lemma.** $J$ is triangle-free of diameter two with independence
eight. $X,Y$ are disjoint tops. Every top meets their union. The 3,360
tops include 630 of state 0 and 622 of state 1. The union of the tops
of each state is the whole complement of its forbidden list.

* Every $R$ with $e_J(R)\le 2$ has a state available.
* If $e_J(R)+|R\cap X|\le2$, state 0 is available. If
  $e_J(R)+|R\cap Y|\le2$, state 1 is available.
* The 19 indices outside $X\cup Y$ have a partition $\mathcal S$,
  each part $S$ admitting a fixed pure completion $Q_S$ with
  $Q_S\setminus(X\cup Y)=S$. Use the nine lines headed
  `protected` in [Checks.txt](Checks.txt).

In fact the minimum edge count of a hit of all pure tops is five.
The least cost $e_J(R)+|R\cap X|$ to block state 0 is three.
The independent set $\{0,3,4,7,9,13,29,33\}$ meets $X$ three times
and hits every state 0 top. The construction only uses the bounds at two.

**Finite proof.** [check.py](check.py) builds neighbourhoods from
the differences, grows all independent subsets in increasing order,
and checks the entire list of tops. For each state, an index has a
bit mask of all tops of that state omitting it. Intersect these masks
as indices are included in $R$, starting with all bits. At each node
check the required implications for the two resulting masks. Adding
an index adds precisely the number of neighbours already chosen to
the edge count. Stop a branch only above four edges. Every subset
through that bound has a unique increasing path, and all its prefixes
pass the bound. This includes $X,Y$ themselves, singleton exceptions
for both lists and internal and external costs together. The counts
by edge number $0,1,2,3,4$ are $73926,393435,1147615,2778755,5656455$.
The checker verifies the matching hits, all completions and the two
link formulas directly. No search program, solver or fitted witness
choice is trusted.

## 2. The core and one layer

### Marked core

Use $d$ disjoint cores, one for each root $a$. Start each with the
cone at $a$ over $(0,1,2,3,4)$ and $(0,5,6,7,8)$, closing both cycles.
Use the distant equality and inequality senders of
[Forced §1](../../DegreeThree/Forced.md) to prescribe every edge
of these cycles relative to one fresh reference edge as above.
Use a fresh sender interior for each prescribed edge.
Use **two** copies of this prescription with separate interiors and
separate references on the same cycles. No sender attaches to $a$.
The sender theorem gives both allowed assignments. Distance at least
four between signals means a private vertex sees old vertices only
on one signal. Thus no new triangle mixes pieces and there is no
$K_4$. Discard edges in no triangle within the core. This leaves all
constraints unchanged. Write $Q$ for the union of cores, $D$ for
the roots, $L=Q-D$, $q=|Q|$ and $\ell$ for the total triangle count.

There is a good signing off the roots. The two possible signs at
spoke 0 each force an alternating propagation failing on one of the
closing edges. Deleting a clause leaves an odd cycle with a tree
attached. Alternate the spokes on that cycle except for an equal
pair opposite the closing edge colour, then alternate along the tree.
The explicit check gives five assignments per single removal.
Each intact core is noncolourable. Exactly these ten link edges are
present per root, since all further edges outside $Q$ will be bare.

In every good terminal signing each link edge $xy$ has at least two
different common neighbours in $L$ on the **opposite** sign from $xy$.
Within either prescription, if there were none one could switch $xy$
and use a solution omitting its clause. The solution violates that
clause, hence both spokes have the original sign of $xy$ and the
switch fixes their triangle. This would colour that one-prescription
core. A centre cannot lie on the link, which is triangle-free. The two
prescriptions therefore supply distinct centres.

### Selector and groups

Use one full binary tree with a leaf for **every** triangle of $Q$,
including triangles off the links. For each $v\in Q$ make a marker
$p_v$ seeing $v$. A leaf sees the three markers of its triangle.
At every internal node make a bare edge, one end seeing all leaves
in the left subtree, the other seeing all leaves in the right.
Add three isolated auxiliary vertices called triggers. Denote the
graph of markers, leaves, internal pairs and triggers by $T$.
These edges and marker contacts create no triangles.

Write $h_0=q+\ell-1+3$. The safe cap on $Q\cup T$ is at most $h_0$.
Indeed $j>0$ selected leaves branch at exactly $j-1$ internal nodes,
losing those pairs. The tree bonus of at most one is paid by an
empty core-marker pair since each chosen leaf excludes its three
markers and safety forbids its triangle. With no leaf there is no
bonus. For a triangle $A$, let $D(A)$ consist of its leaf, a compatible
end of each internal pair, all markers outside $A$ and the triggers.
It has size $h_0-2$. In $D(A)\cup A$ the only edges are those of $A$.

Partition $T$ into ordinary coordinates $t$. Each part $T_t$ is a
singleton except that **all** root markers form one last part. Order
the three triggers first. Write $O$ for the coordinate set, $m_0=|O|$
and $T_P=\bigcup_{t\in P}T_t$ for $P\subseteq O$.
Give each coordinate $b$ additional independent points $E_t$, and
put $G_t=T_t\cup E_t$. Use three further neutral coordinates and one
distinguished neutral coordinate $\rho$. Denote all coordinates by
$I_0$. For each $i\in I_0$ use an independent blowup of $J$ with
$k_i$ vertices per index and complete joins on its edges. Switches
have no edges between them inside the layer. A list means all vertices
of its named indices. Every member of $G_t$ sees $X$ at $t$ and no
other switch. A pure pattern specifies bits at all coordinates,
written $(P,\eta)$ with state 1 on precisely $P$ among ordinary
coordinates and the four neutral bits given by $\eta$.
A regular list at a coordinate of bit $j$ means $L_j$.

### Guards, pattern sets and sizes

For every $i\ne\rho$ in $I_0$ and $v\in Q$ make one guard family.
Its trigger $t$ is the first trigger different from $i$. For each
choice of regular bits off $i$ with bit zero at $t$, and each
$x\in V(J)$, create a guard. It sees those regular lists, $N_J(x)$
at $i$, the whole group $G_t$ and the core point $v$. These are all
its neighbours. Guards are independent.

For a fixed pure pattern and a chosen switch top per coordinate,
a guard is active if it misses those classes. Outside its special
coordinate $i$ there is only one possible assignment, since a pure
top meets the other list. At $i$ the list $N_J(x)$ misses the top
precisely for its eight members, by maximality. Thus the active count
is
$$
 h(P)=8\,\#\{\text{families with trigger outside }P\}.
$$
It is independent of the neutral bits and of the particular pure tops.
Write $h_*=h(\varnothing)$. Take
$$
 b\ge h_*+|T|+3q+10,\qquad c=bm_0+h_0.
$$
For each proper $P\subsetneq O$ and each $\eta$ form an independent
pattern set $Z_{P,\eta}$ of size
$$
 z_P=c-b|P|-\alpha(T[T_P])-h(P)\ge q+1.
$$
Assign one vertex to each core point and all surplus to roots in
any fixed way. Write $t_P$ for the first omitted coordinate. Each
pattern vertex assigned to $v$ sees the regular lists everywhere,
$v$ and all of $G_{t_P}$ **except** $p_v$ if present. In the last
group it omits only that individual marker. There are no other
contacts. No pattern set is used at $P=O$.

Every added edge is bare. The groups are independent and meet their
own switch on $X$. A guard or pattern vertex meeting a group uses
$Y$ there, and the possible core-marker conflict was excluded.
The special list is independent by triangle-freeness. No two guards
or pattern vertices are adjacent.

Let $s$ be the entire nonswitch order at this stage, including $Q$.
Take all $k_i>s+4$, with the sizes off $\rho$ fixed first. Write
$M=k_\rho$, to be made large, and
$$
 k=8\sum_{i\in I_0} k_i+c=8M+k_0.
$$
The layer private set $V$ consists of everything just built off $Q$.
Write $b_0=|V|-35M$, independent of $M$.

### Cap and covering sets

A safe set on $Q\cup V$ takes at most eight indices per switch.
Losing one index gives at most $8\sum k_i-\min k_i+s<k$ points.
Otherwise the occupied indices are tops. Partial occupation excludes
the same outside points as full occupation. With all tops pure, at
$P=O$ every guard is barred and the selector plus extras gives at most
$c$ nonswitch points. For proper $P$, the group contribution is at most
$b|P|+\alpha(T[T_P])$. There are at most $h(P)$ guards and the core
together with the only possible pattern set contributes at most $z_P$,
by matching each core point to its own assigned pattern vertex.
The sum is $c$.

With a mixed top no pattern vertex is available. Let $P$ be just the
ordinary state 1 coordinates. A mixed ordinary top excludes its group.
There are at most eight available guards per family. If $P$ is proper,
$b(m_0-1)+|T|+q+h_*<c$ suffices. If $P=O$ the triggers still bar every
guard and the selector suffices. This proves the safe cap bound $k$.

For any proper pure pattern take the full chosen classes, $E_t$ for
$t\in P$, a maximum independent subset of $T[T_P]$, all active guards
and all of $Z_{P,\eta}$. This is a **host-independent** $k$-set in
$V$, called a standard set. Active guards and the pattern set target
only omitted groups and unused core points. Every core point has a
neighbour in each standard set by its assigned pattern vertex.

Let $\mathcal B$ be all standard sets with the top at $\rho$ exactly
$X$ or $Y$. Their number is independent of $M$ since whole classes
are used. They cover every private point off $\rho$.

* A pattern vertex uses its own pattern, taking $X$ at $\rho$ for
  bit zero and $Y$ for bit one. For a guard use its regular bits and
  choose a pure top containing its special index $x$. This is possible
  by §1. Its trigger is omitted.
* A group point uses $P=\{t\}$, with its independent part $T_t$.
  A switch point off $\rho$ uses any pure top through its index and
  the necessary bit there, with other ordinary bits zero.

We also need the following pair coverage. In any full ordinary pattern
with pure tops and $\rho$ top $X$, take the full switch classes, all
extras and $D(A)$ for a triangle $A$. **Any two** of these private
points lie together in some member of $\mathcal B$. Keep their
switch tops where specified and keep the top $X$ at $\rho$. Include in
$P$ just the ordinary coordinates of their switch or group points.
Then $|P|\le2<m_0$. On $T_P$ there is at most one edge. This holds
even for the last part since a triangle contains at most one root,
so a leaf sees at most one root marker. Thus the required independent
selector points extend to a maximum there by taking all isolated points and one end of
the possible edge. This proves the claim.

## 3. Disjoint response to a row

Fix any signing and sign off $D$. Suppose $A$ on $V\cup L$ induces
at most two old side edges, **none a link edge**. We construct a
disjoint side-independent $k$-set. At each root there is an opposite
link edge $xy$ outside $A$. Otherwise the link points in $A$ form
an independent cover of the opposite edges, giving the chosen sign
to their spokes and the other sign to the remaining spokes, a solution.

At each switch let $R_i$ be the indices touched by $A$. Their induced
edge counts sum to at most two. For an ordinary coordinate choose 1
when $A$ misses $G_t$ and 1 is available, and 0 otherwise. If $A$
meets $G_t$, one such contact gives
$e_J(R_t)+|R_t\cap X|\le2$, so 0 is available. All other choices
exist by §1. Take any available neutral bits. Choose disjoint switch
tops of these states, using their full classes, with union $B$.
If $A$ misses the $X$ classes at $\rho$, we may and will use $X$
there. The changes below never need to change $\rho$.

At $P=O$ use, for any root $a$ and its missed opposite edge $xy$,
$$
 B\ \cup\ \bigcup_t E_t\ \cup\ D(axy)\ \cup\ \{x,y\}.                 \tag{1}
$$
The sole induced host edge $xy$ is absent on this side. This set
has size $k$ and avoids $p_a$.

For proper $P$ start with the standard set for these choices. Only
a guard or a pattern vertex $w$ can meet $A$. Use $t$ equal to its
trigger or to $t_P$ respectively. If such a $w$ is in $A$, its
list $Y$ at $t$ gives $e_J(R_t)+|R_t\cap Y|\le2$. So 1 was available
and $A$ meets $G_t$.

Call a guard or pattern vertex of $A$ charged if it sees a point of
$A$ in its designated group or its assigned core point in $A$.
There are at most two charged vertices in the **entire** layer,
each using a distinct edge. For each one choose a different
nondistinguished neutral coordinate regular for it, possible with
three choices and at most one special per vertex. Set that bit
opposite to the vertex's regular bit there. Indeed the local edge
count plus the number of row indices on its list is at most two,
so §1 gives that opposite state. The new top meets the old list.
Rebuild the standard set. This excludes even charged vertices which
were inactive before rebuilding. The ordinary choices are unchanged.
This reasoning uses the **same** two-edge budget for all coordinates,
including two separate one-edge exceptions.

Any remaining intersection must be an uncharged pattern vertex
assigned to $v$ with $A\cap G_{t_P}=\{p_v\}$. This identifies a
single $v$. All triggers precede the markers, so no guard is active.

* If $v\notin D$, substitute $v$ for its unique assigned vertex.
  It is outside $A$ by the uncharged condition. Its marker is absent,
  no other core point is used and no remaining selected vertex sees it.
* If $v=a\in D$, the last group is the only one omitted. Change to
  state 1 there, available by the same $Y$ test. The row misses its
  extras and **every other** root marker. Use (1) at $a$.

This proves the response with two possible defects. In the independent
case where $X$ is used at $\rho$ we record additional protection.

**Pair property.** Suppose each member of $\mathcal B$ has a common
neighbour for the whole set on the old side, off $D$. Then every
pair of the response in this independent case has an old common
neighbour.

* Private pairs belong to a member of $\mathcal B$ by §2, since a
  proper response uses a subset of a standard set on its private part.
* A switch point off $\rho$ and a core point $v$ use their guard
  family, taking $x$ adjacent to the index of the switch point.
  At $\rho$ the point is in $X$, so use any pattern vertex assigned
  to $v$ with regular list $X$ there.
* A group point at $t$ and $v$ use a pattern vertex for $O-\{t\}$
  assigned to $v$. The only omitted contact could be $p_v$, already
  adjacent to $v$. If a pattern vertex and $v$ occur together it
  is after substitution. Every remaining pattern vertex sees $p_v$,
  which sees $v$. There is then no active guard.
* Two core points occur only in (1). Use an opposite centre from §2.

Consequently insertions alone in a triangle-free final graph cannot
hit this response. We do **not** use this last inference after an
erasure.

## 4. The outer graph, cap and actual route

Use two copies $V_0,V_1$ of the layer with **the same** $Q$,
including its senders. Write $W_i$ for all points of $X$ at $\rho$
in $V_i$. Join $W_0,W_1$ completely. These are the only edges
between the private layers. Each $W_i$ is independent with no core
contacts. Below $j=1-i$ when discussing the two sides of this outer
construction. These indices have no relation to the signs.

Take $M$ large enough that
$$
 M>s+4,\qquad 3M\ge b_0+2|\mathcal B|+4,\qquad
 38M\ge k+g+12 .
$$
All are possible since $k=8M+k_0$. There will be one target $z_t$
per label $t$ in a set of $m$ labels. Use the following types.

* For **each** direction $i$ make $19M$ private pairs of labels,
  partitioned into groups indexed by $S\in\mathcal S$, with $|S|M$
  pairs in group $S$. Call them protected in direction $i$.
* Make $g$ free pairs of labels.
* Add singleton private labels for the score and any further padding
  as specified below.

The only edges on the targets are between the two targets of each
pair, private or free. Make independent classes
$U_i=\{u_{i,t}:t\text{ a label}\}$. A cross edge $u_{0,p}u_{1,q}$
is present unless $p=q$ or $p,q$ are in the same free pair.
In particular a private pair has both off-diagonal cross edges.
For compatibility across classes, call a free pair one block, and
**each individual private label** its own block. Thus the cross edges
join precisely different blocks.

Each $u_{i,t}$ sees $z_t$ and a prescribed standard set
$B_{i,t}\subset V_j$ of size $k$. Use the same prescription on both
labels of any pair, and the same default member of $\mathcal B$
for all free and singleton labels in a fixed direction. Here and
below we identify the two copies when specifying their sets.

**Private prescriptions for $U_i$.**

1. For pairs protected in direction $i$, use the top $Q_S$ at $\rho$
   in $V_j$ according to their group. Take any standard set with
   that top, for example with $P=\varnothing$ and its required bit
   at $\rho$. Thus the $|S|M$ private points over $S$ there see
   exactly the $2|S|M$ class points of this group in $U_i$.
2. Use the $19M$ other private pairs, protected in direction $j$,
   for members of $\mathcal B$. Allocate distinct pairs to the
   $16M+b_0$ points over $X\cup Y$ or outside the distinguished
   switch in $V_j$, choosing a member containing that point.
   Allocate two more pairs per member of $\mathcal B$ using that
   member. Fill unused slots by the default.

In (1) biject the points over $S$ with the pairs of that group.
Together with (2) this assigns **each** point of $V_j$ a different
private pair whose two $U_i$ points both see it. Extra incidences
do not cost anything. Each point of $V_j$ has at least four
$U_i$ neighbours. This follows from the two repetitions for points
covered by $\mathcal B$ and from $2|S|M\ge4$ for the other points. Every member of $\mathcal B$ in $V_j$ has common neighbours
in $U_i$ as required by §3.

Before singleton labels let $h$ count all vertices so far, including
targets, classes, guards, pattern vertices and both private layers.
For each root add $10h$ singleton labels with their target and both
class points. Join each such target to that root. Arbitrarily many
further singleton labels can be added with no root contacts.
Update $m$ accordingly. There are no further edges.

The outer edges are all bare. In particular the ends of a cross
edge have separate targets and prescriptions in different layers.
One class point sees a host-independent set in a single layer and
its target misses that set. The two class neighbours of a target are
nonadjacent, and paired targets have different labels. No outside
vertex sees both ends of a $W_0$–$W_1$ edge. The only triangles of
the host remain those of $Q$, so it is $K_4$-free and all original
markings and full links are as claimed.

### Counting and the unedited extension

Set $C=m+k$. The terminal order is
$N=q-d+2(35M+b_0)+3m$. For each free pair $p,q$ put one new
vertex with row
$$
 \{u_{0,p},u_{0,q},u_{1,p},u_{1,q}\}.                            \tag{2}
$$
Use no new edges among new vertices. The rows are independent.

For a safe choice of old host vertices, with or without roots,
allow in addition any of these new vertices missing their contacts.
If just $U_i$ occurs among the classes, $V_i\cup Q$ contributes at
most $k$. Count the rest against the $m$ labels of $U_i$.

* Each selected target costs its own absent label.
* Each selected point of $V_j$ excludes the two labels of its
  assigned private pair. At most one has been used by a target.
  Use the other one.
* Every selected free vertex similarly costs one of its own two
  missing labels, at most one of which pays for a target.

All charges are distinct. If both classes or neither occur, at most
four class vertices occur and at most $m-38M-g$ targets. Even the
more generous bound
$$
 8+(m-38M-g)+2k+g+1\le C                                      \tag{3}
$$
suffices. Summing the two layer bounds can count core points twice.
This proves the ambient upper bound and works on all independent
sets of each unedited side with (2), since the old part is safe.
$U_i$ together with any standard set in $V_i$ attains $C$ already
in the host. Padding by one singleton label raises the cap by one.

### Liveness and stopping

Use [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean),
in particular `route_suffix` and `adaptive_walk_route`. Live vertices
belong to minimal noncolourable marked witnesses. They lie in $Q$.
Every remaining root after any prefix of root deletions is live
by minimizing inside its intact core, colourable off that root.
Deleting all the roots allows a good signing. With $M_v$ the current
marked degree into the live set and $B_v$ the current bare degree
into the remainder, the first trial maximizes $2M_v+4B_v$ and the
adaptive minimum maximizes $3M_v+2B_v$, as in
[Walk §§1–2](../36-synthesis/Walk.md). Nonroot live vertices have
both degrees at most $h$. The singleton enlargement raises none
of them since the prescriptions lie off $Q$. Each surviving root
has $B_v\ge10h$. Both choices therefore strictly prefer roots.
When at least two remain the first trial fails the colourability
test and consumes **no** deletion. The adaptive step deletes one
root and is nonterminal. With one remaining, the first trial succeeds
and makes the final deletion. The size and energy floors follow
from a live witness by `trace_floor` for the applicable witness bounds,
as in the cited route. More explicitly,
[Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) and
[AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean)
give shortfall $2(C-8-B_v)-(M_v-8)$ and adaptive score
$2(C-8-B_v)-3(M_v-8)$. Thus for three roots there are two nonterminal
steps and one successful first trial. Ties between roots do not matter.

## 5. What survives two arbitrary edits

Fix a signing and sign. All subsequent tests use a **single** final
old graph $K$ obtained by toggling at most two unordered old pairs.
We impose no condition on intermediate graphs. We may assume the old tests
of §1. Let $A$ be any independent row of $K$ meeting every top of $K$.
Write
$$
 P_i(A)=\{t:u_{i,t}\in A\}.
$$
We first prove both projections are nonempty. We will then bound
their simultaneous use by any collection of new vertices.

**Link erasures are impossible.** Suppose a present link edge $xy$
is erased. For either of its two opposite centres $z$ from §2,
take all of $U_i$, full switch tops in state 1 in $V_i$, all extras
there, $D(xyz)$ and $x,y,z$. This has size $C+1$ and sole original
side edge $xy$. If there is also an insertion, it can affect at most
one layer's choice unless both endpoints are core points. In the
latter case it can affect at most one centre since the only common
core pair is $xy$. A surviving set violates the old cap.
Thus $A$ satisfies the two-edge and no-link-edge conditions of §3
in both layers, whatever the other erasures are.

**Permanent independent sets under legal insertions.** The sets
$U_i\cup B_{j,t}$ stay independent. Indeed two class points have
at least $m-4$ common opposite-class neighbours. A point of $U_i$ and a
point of $V_i$ have at least two as well, since the latter sees at
least four points of $U_j$ and at most two labels are incompatible
with the former. Inside $B_{j,t}$ there are at least two common
neighbours for every pair, by the paired prescriptions or the
repetition of the default. For an insertion at most one erasure
can accompany it, unable to break two paths through distinct
neighbours. This also protects $U_i$ against all points in $V_i$.
A point $u_{i,t}$ and $v\in L$ have at least one common neighbour
via the pattern vertex assigned to $v$ in $B_{i,t}$. We only use
this last protection without erasures.

**No class-to-target incidence can be erased.** If $u_{i,t}z_t$
is erased, $U_i\cup B_{j,t}\cup\{z_t\}$ has size $C+1$.
An accompanying insertion within the first two parts was just
excluded. The other class point $u_{j,t}$ protects $z_t$ with
$B_{j,t}$ and with every class point of $U_i$ outside the block
of $t$. In a free block its mate's target protects the pair with
the mate's class point. All these paths survive the stated erasure.
The displayed set violates the old cap.

**Both projections.** With erasures alone use §3 independently
for each $i$. The disjoint response together with $U_i$ would be
a missed top if $P_i$ were empty.

With insertions alone, $A$ misses some $W_i$ since the two are
completely joined. Use $X$ at $\rho$ there. The pair property of
§3 and the class protections above keep this response together with
$U_i$ independent. Thus $P_i$ is nonempty. Any $t\in P_i$ excludes
$B_{i,t}$ from $A$, and the surviving top $U_j\cup B_{i,t}$ forces
$P_j$ to be nonempty.

For one insertion and one erasure, choose $i$ so the insertion is
not internal to $U_i\cup V_i\cup L$ except possibly within $L$.
This is possible by the intersection of the two domains. If internal
to $L$, only an inserted opposite link could spoil the §3 response.
Its two common neighbours prohibit that insertion even after one
erasure. Thus again the response forces $P_i\ne\varnothing$.
If $P_j$ is empty, every contact $u_{i,t}$ in the row must have
lost an edge to $B_{i,t}$, or $U_j\cup B_{i,t}$ is missed.
There is only one erasure, so $P_i=\{t\}$. If the insertion
touches any target, the response on $j$ is unaffected and already
gives a contradiction. Otherwise take the response on $i$, replace
$u_{i,t}$ in its class completion by $z_t$, and get a missed top.
Indeed the target misses the entire layer and $L$ after deletion of
the roots, and $A$ cannot contain it. This finishes the mixed case.

## 6. No collection can gain more than $g$

From now on fix the edits globally for all rows. An aligned row
has its two nonempty projections inside one common block. With no
cross erasure all rows are aligned. A singleton projection
$P_i=\{t\}$ always excludes $z_t$ by §5.

### At least one insertion

There is at most one erasure. First exclude rows using a cross
erasure. Such an erasure must join different blocks, say at
$u_{i,p}u_{j,q}$. If both projections are singletons, the row misses
both sets
$$
 (U_i-\{u_{i,p}\})\cup B_{j,q}\cup\{z_p\},
 \qquad
 (U_j-\{u_{j,q}\})\cup B_{i,p}\cup\{z_q\}.
$$
They were independent tops, are disjoint, and at most one can be
spoiled by the one insertion. Otherwise one projection is a
singleton, say $P_j=\{q\}$, and $P_i$ contains $p$ and at least one
label in the block of $q$. Indeed each extra label on either side
must be in the opposite endpoint's block, and extras on both sides
would conflict with each other. The row misses
$$
 (U_j-\{u_{j,q}\})\cup B_{i,q}\cup\{z_q\}.                       \tag{4}
$$
The extra contact excludes $B_{i,q}$ by equality of prescriptions
within a block. This top survives. Besides §5, $u_{i,q}$ protects
$z_q$ against $B_{i,q}$ and against $U_j$ outside its block,
since the erased cross edge has $i$-label $p\ne q$. A free mate
is protected by its target. Thus no such row works.

For aligned rows choose **one direction $i$ for all rows** as follows.

* If the erasure is a class-to-prescription incidence, take $i$ so
  that all incidences from $U_j$ to its prescriptions are intact.
* With a different erasure, take $i$ so the sole insertion does
  not join a target to $U_i\cup V_i$. The two possible domains
  for that nontarget endpoint are disjoint.
* Without an erasure, take either direction.

In this direction every singleton $P_i=\{t\}$ would miss
$$
 (U_i-\{u_{i,t}\})\cup B_{j,t}\cup\{z_t\}.                       \tag{5}
$$
The opposite projection is in the same block and excludes the
entire prescription. The set is independent by §5 and the direction
choice. In detail, in the first and third cases $u_{j,t}$ protects
the target against the prescription and points outside the block,
and the mate's target protects it at a free mate. In the second
case no such insertion occurred. This includes the possibility
of erasing a target-target edge. Consequently $P_i$ is a full free
pair $p,q$. For any two rows using this pair, both contain $u_{i,p}$
and both miss the same near
$$
 (U_i-\{u_{i,p},u_{i,q}\})\cup B_{j,p}\cup\{z_p\}.              \tag{6}
$$
This is a subset of the surviving set (5) for $t=p$. The new
vertices cannot be adjacent since their rows intersect. Taking
the near with them violates the cap. Thus each free pair pays
for at most one row.

In the absence of erasures, every common-neighbour protection used
here and in §5 survives any number of insertions. The same proof
therefore gives the stated insertions-only strengthening.

### Erasures alone, including two cross erasures

If the targets indexed by $P_i$ are independent in the original
graph, combine all those targets with $U_i$ minus the projected
points and the disjoint response of §3 on layer $i$. This gives a
missed top. It follows that each projection contains the labels of
a whole target edge, either private or free. A private singleton
label without a mate cannot serve this purpose.

These two whole pairs must be the **same**. Distinct pairs would
require all four cross erasures between them. If the common pair
$p,q$ is private then exactly its two off-diagonal cross edges
were erased, and there is no room for another projected point.
Here the four endpoints, even with arbitrary other contacts,
are ruled out by the following replacement.

Use the direction $i$ protecting that private pair, in its group
$S$. Drop from $U_i$ the $2|S|M$ points of the entire group. Take

1. the remaining points of $U_i$ and the standard set $B_{j,p}$ in $V_i$,
2. all $|S|M$ points over $S$ at $\rho$ in $V_j$,
3. one target outside the row from every pair of that group.

There is a choice in (3) because the target edges remain intact.
In (1) the prescription is missed via $u_{j,p}$, and in (2) via
$u_{i,p}$. The points in (2) see only the dropped class points
in $U_i$, are independent by the completion $Q_S$, and are outside
$W_j$, so do not conflict with (1). The targets see only dropped
labels in $U_i$, and have no layer contacts. The size is exactly
$m+k$. This is a missed top in the actual edited graph. In
particular this argument imposes no restriction on the row's
contacts among the other targets, the two layers or the core.

It remains that both projections contain the same free pair $p,q$.
An extra class point in either direction costs both cross erasures
to the opposite pair. Across **all rows of this pair** there is
therefore one direction $i$ with $P_i=\{p,q\}$ for all of them.
If there are no extras, choose $i$ so at most one edge from the
two opposite class points to their common prescription was erased.
If there are extras, both edits are cross erasures and all those
incidences are intact. In either case the entire prescription is
excluded from each row, since it is seen twice. The common near
(6) survives and is missed. Repetition is impossible as before.

This proves the upper bound $g$ without fixing any part of a
successful partial extension. The witnesses are actual independent
sets of $K$. They do not have to extend to larger ones. In particular
at $g=2$ the singleton and pair tests already rule out every triple
regardless of its internal graph. No third-rank assumption is needed
for rejection.

## 7. Matching price of three

Choose two different **private** target edges, with labels $p,p'$
and $q,q'$. Erase $u_{0,p}u_{1,q}$ and $u_{0,q}u_{1,p}$. Insert
$z_pz_q$. Keep all the rows (2). Give one further vertex the row
$$
 \{u_{0,p},u_{1,p},u_{0,q},u_{1,q},z_{p'},z_{q'}\}.
$$
Use no edges among the new vertices. The inserted edge has no old
common neighbour since the targets have distinct labels and distinct
mates. All rows are independent in the result.

For any independent selection, its old part in a layer together with
$L$ still satisfies the unedited layer bound. With both classes
represented there are at most eight class points, since each point
has at most two original nonneighbours across and at most two more
from erasures. Thus (3) handles both classes or neither, even with
all new vertices. With just $U_i$ use the label count of §4, valid
directly since all edges used for those charges survive. If the
additional vertex occurs, labels $p,q$ are missing and neither
$z_{p'}$ nor $z_{q'}$ occurs. For these two private pairs any charge
to a selected point of $V_j$ can be placed on $p'$ or $q'$ respectively,
since such a charge excludes both class labels. At most one of
$z_p,z_q$ occurs by the insertion. This leaves at least one of $p,q$
spare for the additional vertex. This proves all ranks on one final
graph, including any old independent sets newly exposed by either
or both erasures. The construction works on every signing and sign.

## 8. Replay, provenance and hand-off

The refreshed source `research/rr-36-synthesis` is
`382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, exactly the reference.
There are no intervening changes. The separate inputs are 31 at
`dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500` and 32 at
`8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088`. See also the selector
in [Release](../../Traces/Release.md) and the distinction between
fixed guards and arbitrary old edits in [Hitting](../../Traces/Hitting.md).
Publication is confined to `RamseyRelative/Parallel/42-resistance/` on
`research/rr-42-resistance`.

Run in the repository root with Bash and standard-library Python
(tested with 3.12.16). The fixed witness lists and the exhaustive
proof procedure are all in the checker. There are no network inputs,
random choices, search dependencies or timeout branches.

```bash
set -euo pipefail
d=RamseyRelative/Parallel/42-resistance
out=$(mktemp)
(ulimit -t 120; ulimit -v 262144; python3 -B "$d/check.py") > "$out"
diff -u "$d/Checks.txt" "$out"
```

The limits are 120 CPU seconds and 256 MiB virtual memory. The
local replay used about ten user CPU seconds and under 16 MiB peak
resident memory. [Checks.txt](Checks.txt) is the expected complete
output. The finite certificate is the circulant, lists, partition
and explicit hits in the checker, verified by exhaustive subset
generation independent of how they were found. The negative
large-host result is proved symbolically in §§2–6. No search of
the parametric host is presumed complete. There is no new
kernel-checked result or endpoint change.

**To synthesis.** Record exact edit price three for the next vertex
on this family. Specialize to $d=3,g=2$ for the question and
$d=1,g=0$ for the one-step variant. The proof works simultaneously
on both signs and universally over terminal signings, using disjoint
links as a construction choice. It asserts no structural restriction
on other hosts. The first open implication for this approach is
whether a budget of **three** suffices universally in the three-root
question. The exhibited repair uses the private target edges, which
need not exist on a general route. The unrestricted Ramsey-relative
bridge remains open.
