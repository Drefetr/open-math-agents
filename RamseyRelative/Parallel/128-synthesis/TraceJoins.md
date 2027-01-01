# Joining the blockers that actually coexist

The two links can both have arbitrarily large chromatic number and still
admit a funded join. We can orient different parts of one installation
in opposite directions. The parts are determined by the joint traces
of actual maxima. Section 4 realizes arbitrary coexistence relations,
including two opposite answers with identical links, order and cap.

## 1. A deletion price with support restoration

Use [ReturnJoins](ReturnJoins.md) notation. Open distinct $p,q$ in a
$K_4$-free graph $G$ of safe cap $c$, also delete $Y$, and in the
induced remainder $H$ assume the surviving links $A,B$ have distance
at least three. We allow a further vertex deletion $Z$ in $H$ and
arbitrary additions between surviving $A,B$. The target is intrinsic
cap at most $c-1$.

Call two cells of $A\times B$ clashing if they agree in one coordinate
and the other coordinates are adjacent. Every new triangle uses exactly
two clashing cells, by distance and bipartiteness of the additions.
The old edge they support was already marked in $G$. Hence every
output safe set was originally safe. A new four-clique is exactly a
filled rectangle on two opposite link edges (any outside vertex
would give an old common neighbour, and each link is triangle-free).

Fix a set $R$ of internal link edges allowed to gain a new tip and a
mask of cells omitting at least one corner of every such rectangle.
Use the following records **before** choosing $Z$.

* Take each originally safe $c$-set $T$ in $H$. For every old edge
  in $T$ outside $R$, choose a common tip in $H$. Keep all possible
  simultaneous choices as separate records, none if a choice is
  impossible. The physical support is $T$ together with the chosen tips.
* An action uses masked-in cells inside $T$. It is either a single
  cell required to stay bare or two clashing cells. Reject clashes
  supporting an edge outside $R$. Two actions are incompatible if
  together they produce any such rejected clash or a clash involving
  a cell required bare by either action. Reusing a cell is allowed
  subject to these rules.

Keep any fixed submenus, possibly empty. A core is an inclusion-minimal
family of records admitting no compatible choice of one action each.
Form a hyperedge for each core by taking the **union** of its physical
supports. Then the minimum further deletion enabling these menus is
exactly the transversal number of these hyperedges. Indeed a record
survives iff its support misses $Z$, and all its actions then still
exist. A core disappears iff one of its records disappears. Every
infeasible remaining family contains an original core.

Compatible choices suffice. Install their union. A surviving safe
$c$-set would have had a surviving record since each selected old
edge outside $R$ must still have an old tip. Its action gives a bare
edge or a triangle inside it. Conversely, given a successful installation,
take its cells as mask and precisely the old edges receiving new tips
as $R$. Each surviving record now has every selected old edge supported
and no old triangle. Thus it must be barred by an action in the
installation. These actions are jointly compatible. Consequently
minimizing the transversal number over masks and $R$ with full menus
gives the **exact** deletion price for this opening. This description
does not require polynomially many records.

At maximum order $n=L(C)$ at the least failing cap $c=C$, put
$b=n-M(C-1)-2$. Every price above is at least $b-|Y|$, since a
cheaper installation has order greater than $M(C-1)$ at smaller cap.
This uses no secondary minimization.

## 2. Binary choices with actual tips

Each $T$ contains a blocker on either side, since otherwise we could
append the corresponding pivot in $G$. Nominate one on each side,
$E_T,F_T$. Each is a link edge or a singleton originally bare to its
pivot, hence isolated in that link in the singleton case.

Allow new support only on $B$ edges. Choose $x_T\in E_T$ and join it
to every point of $F_T$. It suffices and is exact for the requirement
of independent new neighbourhoods at all $B$ points with these choices
to forbid
$$
         x_T\sim x_{T'}\quad\text{when } F_T\cap F_{T'}\ne\varnothing .
$$
No mask is needed here. Independence prevents a four-clique and
support on $A$. An edge $F_T$ gives a triangle, a singleton gives
a bare contact. The same core price applies by the survival proof
above. Records with identical choices and constraints may share a
variable after deletion.

This is 2-SAT. Singleton choices cannot clash. In an unsatisfiable core
there are implication paths both ways between opposite choices of one
variable. Indeed in the absence of such a pair, taking the later of
each complementary pair of strongly connected components in a
topological ordering satisfies the implications by contraposition.
Each implication walks two steps in $A$, first across the clash,
then across the next nominated edge to its other endpoint. One path
closed by its starting variable's edge gives an odd closed walk.
The opposite blockers along both paths form a connected intersection
family. The records need not belong to a single maximum.

## 3. Switching direction inside one graph

Now allow all link edges in $R$. On the surviving records join two
records when **some** cells in their nominated rectangles
$E_T\times F_T$ clash. Solve components separately using only their
own cells. Solutions requiring bare hits or triangle hits combine,
since no clash crosses components and the four cells of any forbidden
filled rectangle are connected by clashes.

In particular each component may use either binary direction from
Section 2, tested on these more inclusive records. Or, if both induced
marginals (unions of nominated blockers on each side) are three-colourable,
use the equal-colour construction of [ReturnJoins §1](ReturnJoins.md)
on those marginals, keeping only the contacts in the nominated rectangles.
A singleton against an edge retains both cells, and two edges retain a
bare equal-colour hit. Two singletons retain a bare hit. Removing other
cells preserves these certificates. A bipartite marginal alone suffices
by choosing one shore and all isolates in the binary test.

Thus for **every** $|Z|<b-|Y|$ and every nomination, one surviving
component must defeat both binary directions, with both marginals
nonbipartite and at least one of chromatic number at least four.
Moreover the unions of supports of minimal connected families failing
all three tests have transversal number at least $b-|Y|$. Failure
persists under connected enlargement by restriction of assignments
and colourings. Hitting all those unions therefore suffices for the
component algorithm. This last price is sufficient for construction,
whereas Section 1 optimizes all joins.

## 4. Arbitrary joint demands at fixed order and cap

Take any two disjoint triangle-free links $A,B$ with edges and any
nonempty relation $\mathcal D\subseteq E(A)\times E(B)$. We realize
exactly these pairs as the maximum traces avoiding $p,q$, with a
spare tip preserving each edge. In particular *all* link joins must
bar precisely this list to lower the cap, subject to four-clique
avoidance.

Start with $U$ consisting of both links and one spare universal tip
per link adjacent only to that link within $U$. Add $p,q$ complete
to their respective links and adjacent to one another, with no other
contacts. Use the [switch construction](PairTraceRows.md) on $U$,
with allowed sets $e\cup f$ for $(e,f)\in\mathcal D$. Pad by repetitions
to any common list length $h\ge|\mathcal D|$. Take $m=|U|+2-4+1$
levels. In each, place the $h$ options at the leaves of a full binary
tree. Each branching node contributes a disjoint switch edge whose
ends see the options in the respective child subtrees. No tree edges
are installed. Join each option to every disallowed point of $U$
by a length-three path with private internals. No gadget touches
$p,q$. All gadget edges are bare, the graph is four-clique-free
and the links remain at distance at least three after opening.

For a safe exact base selection $S\subseteq U\cup\{p,q\}$ the largest
total size is
$$
 |S|+J+m(h-1)+m\,{\bf1}\{S\cap U\text{ lies in some allowed set}\},
 \qquad J=mh(|U|-4).
$$
Each path contributes one interior point unless both terminals occur.
Selecting $t>0$ options loses both ends of exactly $t-1$ switches,
the branching nodes of the selected leaves. Thus there is a net
bonus of one per level precisely when some single option works
without path loss. Zero options always attains baseline.

In the bonus case $|S|\le4$ since each selected pivot costs at least
one endpoint of its side's allowed edge. Without the bonus even the
entire base loses by the choice of $m$. Hence
$c=4+J+m(h-1)$, attained on every allowed trace. After opening, both
edges still have spare tips, and all avoiding maxima have exactly
the prescribed four-point traces on $U$. This proves the claim.
The order and cap depend only on the links and padded length.
These controls fail maximum-order extremality. The independent
options in any one level meet every original maximum, so a new
point seeing precisely those options increases order at unchanged cap.

### Opposite answers

Let each link consist of a triangle-free core $A_0,B_0$ and a separate
edge $a_1a_2,b_1b_2$ respectively. Take both chromatic numbers above
three, with an odd cycle of length $r$ in $A_0$ and $\chi(B_0)>2r$.
They can be arbitrarily large by the shadow construction in
[ReturnJoins §6](ReturnJoins.md), retaining an initial pentagon.

* Demand every $A_0$ edge against $b_1b_2$ and every $B_0$ edge
  against $a_1a_2$. Join $b_1$ completely to $A_0$ and $a_1$ completely
  to $B_0$. These two groups have no mutual clash. Each demanded
  trace contains a new triangle and no four-clique is created.
  Yet if every $B$ vertex had independent new neighbourhood, the
  neighbourhoods of $b_1,b_2$ would be two independent sets covering
  every $A_0$ edge, since an untouched trace survives. Their complement
  is independent, giving a three-colouring. The reverse direction
  fails symmetrically.
* Demand the full product instead. In any join label each $B_0$
  vertex by an edge of the odd cycle on which its two contact bits
  agree, and their common bit. Adjacent vertices cannot share a
  label. Two ones give a four-clique. Two zeros leave the demanded
  edge pair untouched and supported. This would give a $2r$-colouring,
  impossible.

Thus even complete knowledge of both links, order and cap does not
decide this repair in general. The missing extremal step is to use
the order hypothesis to force a cheap transversal or a successful
join for some opening. The realization does not rule that out.

[Checks](trace_joins.py) compare surviving records with recomputed
intrinsic maxima, and test the switch formula and the two directions
on small controls. The unbounded separation is a paper proof.
