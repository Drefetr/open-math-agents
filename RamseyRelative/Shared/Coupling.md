# Coupled obstructions on the common exterior

Use the [alternating root](../Alternating/Split.md). A repair replaces
$v$ by two vertices at cap $C=b+1$ and may change the five remaining
boundary vertices. It keeps **all** adjacencies and nonadjacencies on
$P=F-\{v,p\}-W$ of the chosen sign. A successful construction has
$|P|+7=N+1$ vertices. The two exterior graphs on $P$ can differ.

Write $W=\{a,a'\}\cup\{c,c'\}$. In a chosen sign $H$ with
$J=H[P]$ let $ac,a'c'$ be missing and $ac',a'c$ retained.
Its four rows $A_w=N_H(w)\cap P$ are independent in $J$ and hit
every independent $b$-set (top). Each shore jointly hits every
independent $(b-1)$-set (near). Also $\alpha(J)\le b$.
These facts follow by inserting $v$ and zero, one or two members
of a shore safely in the **original** host. The entire discussion
uses the actual colours of ambient marked edges and keeps ambient
bare edges in both signs when taking the original rows.

## 1. A necessary alternating walk using only top traces

Fix $a,a'$ as anchors. For $w=c,c'$ write
$U_w=N_G(w)\cap P$, $B_w$ for the ambient bare contacts in $U_w$,
and $F_w=U_w\cap(A_a\cup A_{a'})$. The following tests at $c,c'$
are separate. They use the same anchors.

* Choose a subset $X_w$ of $U_w$ containing $B_w$ and avoiding $F_w$.
* On $G[U_w]$ forbid choosing both endpoints of every edge in $J$
  (negative). Require at least one endpoint of every opposite edge
  lying in some **top** of $J$ (positive).

All edges here are marked through $w$. Bare contacts are isolated
and outside $F_w$ since a common contact of opposite shores makes
a triangle. The original $A_w$ satisfies all requirements except
possibly avoidance, by triangle splitting.

**Theorem.** Success at *both* $c,c'$ gives a repair, with no
near-trace clauses in the tests. In particular failure of repair
requires, on **each shore of each sign**, a vertex $w$ with an
odd alternating walk from $F_w$ to $F_w$, starting and ending
positive. Endpoints may coincide. Every positive edge comes from
a genuine independent $b$-set of $J$ and prevents that set from
being independent on the other sign.

**Proof.** Each solution $X_w$ is an independent top transversal.
If it misses a top $I$, adjoin $v,w$ safely. A triangle at $w$
would need an opposite-colour edge of $I$ in $G[U_w]$, covered
by $X_w$. The resulting size $b+2$ is impossible.

Two different transversals outside $A_a\cup A_{a'}$ suffice by
[anchoring the first shore](Completion.md#1-the-test). Assume the
solutions coincide in $L$ and no second outside transversal exists.
If $L$ is empty there are no tops. In this case the first path
test of [Completion §3](Completion.md#3-one-outside-transversal-and-the-path)
uses $L=\varnothing$ and the original row of $p$. Otherwise take
$\ell\in L$. There must be a top $I$ with $I\cap L=\{\ell\}$,
since deleting $\ell$ would otherwise give a second transversal.
Now $I-\{\ell\}$ misses both bare rows and contains no host edge
inside either $U_c$ or $U_{c'}$. In fact any such edge is opposite
and was tested inside **the original top $I$**. Thus insert
$v,c,c'$ safely into $I-\{\ell\}$. The shore is host-independent
and $v$ has no exterior neighbour. Again this gives $b+2$, a
contradiction. This private-top argument explains why the tests
need no general near lists.

To obtain the walk, pin $F_w$ unchosen. A positive edge sends
unchosen to chosen, a negative one sends chosen to unchosen.
A conflict in the closure concatenates two implication paths,
reversing and complementing the second. Conversely a walk as
stated forces a conflict. Absent a conflict, take the forced
values and keep the old choice elsewhere. Any newly broken clause
would have forced its other end. This proves the equivalence.

At least one end lies in the original $A_w$, since that assignment
solves the unpinned system. Such an end is a shared centre on the
missing pair, by disjointness on the retained matching. If both
cross incidences at $w$ have just one common host contact each,
and both are centres of their respective missing signs, then
$F_w$ consists only of the centre of the missing edge at $w$.
The walk is then closed, of length at least five by K₄-freeness.
Every walk argument here allows repetitions. Alternation applies
to consecutive edges of the linear walk, with no closing condition
between the last and first edges.

**Pruning.** It suffices to activate positives in tops meeting
$B_w$ at most once. A missed top has no bare contact and a private
top in the coincidence argument has at most one. More precisely
a nonempty bare intersection there is a singleton in the common
host support of $c,c'$ and outside both anchors. The unpruned
version can also be used without testing whether an opposite
edge is on a top at all, at the cost of a weaker successful test.

## 2. One simultaneous change for both signs

There is also a criterion using no rank lists. Give the two colours
bits $0,1$ and write $s(w)=0,1$ for the two shores. Use a variable
for each marked incidence $(w,x)$ from $W$ to $P$. At an $x$
seeing both shores in the host identify **all** these variables
at $x$. Every such contact is marked. Elsewhere no identification
is needed, even at a common neighbour of the same shore.

For each host triangle $wxy$ with $x,y\in P$ join the variables
at $(w,x),(w,y)$ by an edge labelled
$$
                  d=\operatorname{col}(xy)\oplus s(w).
$$
All link vertices seeing the same $xy$ lie in one shore, since
two on different shores would give a K₄ with $x,y$. Thus duplicate
edges have consistent labels. A rule with label $d$ forbids the
value $d$ at both ends.

**Theorem.** A solution gives a repair on **both** signs.
Indeed give $wx$ the new colour $h(w,x)\oplus s(w)$ using the
solution bits. Keep all other colours. The displayed rules split
exactly the triangles with one link vertex and two exterior
vertices. At a shared $x$ the two opposite-shore contacts have
opposite colours. This splits each triangle with two link vertices
and makes every cross pair of rows disjoint in both signs.
There are no further changed triangles, since $p$ misses $W$ and
$v$ misses $P$. The new signing is good. Its rows therefore pass
the original two ranks. On either sign join a missing pair and
apply [Split §1](../Alternating/Split.md#1-two-competing-completions).
Only the separate resulting triangle-free graphs are claimed.
The seven new sites need not come from a simultaneous host signing.

This system is exact for complementary recolourings of the marked
$W$–$P$ contacts with all cross rows disjoint on both signs.
Indeed disjointness forces the normalized colours to agree at
every identified variable. It is sufficient for arbitrary repair.

**Walk criterion.** A labelled edge $uv$ with label $d$ gives
$(u,d)\to(v,1-d)$ and its reverse-complement implication. A system
is infeasible precisely if some variable has two odd closed walks
with alternating labels, starting respectively with 0 and 1.
These walks connect its two literals in both directions. To see
sufficiency of their absence, order the strongly connected components
of the implication graph topologically, with arrows forward. Choose
at each variable the literal whose component is later. Arrows
preserve truth by the reverse-complement arrows and the strict order
within each complementary pair. This proves the criterion, also
for loops and parallel edges in other applications below.

In particular both signs repair if each component becomes bipartite
after deleting at most one edge. Use a proper two-colouring and flip
the whole component if the deleted rule is violated. Any contradictory
component must involve an identification where the original normalized
colours disagree. Otherwise the original signing solves it. Such a
disagreement requires a shared centre on one of the two signs.

## 3. Allowing different choices on just one sign

Keep the four incidence layers separate. Membership in an adjusted
row now means bit 1. Include bare contacts always, treating only
marked contacts as variables. At each $w$ put the negative edges
of §1, and positive edges of the opposite colour as follows.

* Activate a positive edge if its two ends occur together in a
  top missing $B_w$, or a near set missing the bare contacts of
  **both** members of the shore.
* Alternatively activate every opposite edge to avoid generating
  the lists.

Require a negative edge between $(u,x),(z,x)$ whenever $uz$ is
a retained matching edge and $x$ sees both. Call these the base
rules. They hold for the original rows. As before, each new row
is independent and hits the top traces. A near trace missed by
both adjusted shore rows could take $v$ and the whole shore
safely, by the positive clauses at both vertices. Hence any
solution that also separates $a,c$ gives the joined-pair repair,
using the **adjusted** companion rows. In particular the base
allows changing the other endpoint of a retained matching edge
when a witness requires the change.

**Exact reduction for these rules.** Put
$D=U_a\cap U_c$. This includes mixed-colour common neighbours.
Before imposing separation there are two blocks with no clauses
between them, indexed by $a,c'$ and $c,a'$ respectively. At
$w=a,c$ put a conflict between $x,y\in D$, possibly equal, when
in its block there is an odd alternating walk
$$
        (w,x)\longrightarrow(w,y)
       \quad\text{starting and ending with a positive edge}.
$$
Thus pinning $(w,x)$ out forces $(w,y)$ in. Assign each point
of $D$ to an endpoint that will omit it. A valid assignment must
put no conflict of that endpoint entirely on its side and this
is **sufficient**. Indeed apply the pinning proof of §1 in the
two disjoint blocks. A solution separating the pair conversely
permits such an assignment, breaking ties arbitrarily. This
gives the walk criterion of §2 on $D$ with the two labels now
denoting the endpoints. It includes loops at individually forced
contacts and collective failure without any double loop.
It is exact for these coverage rules only. Neither this reduction
nor §2 proves that failure of a clause system blocks a general
boundary replacement.

## 4. A sharp bound when every pair has a single common contact

Here we count **host** common contacts in $P$. A bound only on
same-colour intersections would leave extra mixed-colour contacts.

**Theorem.** Suppose $|U_u\cap U_z|\le1$ for all four cross pairs.
If just one $w$ has at most five marked exterior contacts, there is
a repair on at least one sign. More generally in a failure the two
contacts shared at every $w$ are forced to opposite colours by the
local exterior triangles at $w$ alone.

**Proof.** In a failure every cross pair must have a shared centre
in the sign missing that pair, by Split. Hence every intersection
is a singleton. At each $w$ its two centres $x_0,x_1$ have opposite
contact colours $0,1$ at $w$. Otherwise one of the prescribed centres
would be absent. Distinct pairs have distinct centres, since a point
seeing three members of $W$ would be the two centres at one vertex.

On the marked contacts of $w$ consider the graph $G[U_w]$ with
bare contacts removed. Its edges are coloured by their original
exterior colours. It is triangle-free by K₄-freeness. Reassign the
spoke colours at $w$ subject only to no edge having its colour at
both endpoints. If $x_i$ can change colour, use sign $i$. The new
row still passes both ranks with its unchanged shore companion by
the safe insertion proof of §3. It is now disjoint from the row
across the missing pair, whose only common host point was $x_i$.
The retained partner already omits $x_{1-i}$ on this sign. This
gives a repair. We have used a one-sign row change here. It need
not give a good signing across the link on the other sign.

It remains to force opposite colours at two vertices. On a bipartite
component proper colourings allow either value at each vertex.
A triangle-free nonbipartite graph of order at most five must be
a five-cycle. Between two prescribed vertices take the even path
around the cycle. Choose an edge outside that path, colour its
endpoints both opposite to its edge colour and alternate around
the remaining four edges. The prescribed vertices have equal
values, so opposite forcing is impossible. This proves the bound.
In particular a failure requires at least nine incident marked
edges at each $w$ in $F$, including $v$ and the two link edges.
It needs at least twelve distinct exterior labels supporting these
triangles, four centres and at least four other points on each
shore, with no further sharing across shores. The same argument
counts only the vertices incident to a local exterior edge.

**Six contacts with nonadjacent centres still suffice.** For the
local conclusion it suffices that the two cross pairs at this $w$
have singleton host intersections. If either point is not the
required centre, the corresponding missing pair is already disjoint.
If opposite colours really are forced on a six-vertex local graph,
then the two centres are **adjacent in the host exterior**.

Indeed the nonbipartite graph contains an induced five-cycle. The
sixth vertex has zero, one or two neighbours on it. With no neighbour
it is free. With one neighbour it does not restrict colourings of
the cycle, since one can always give it the value opposite to its
neighbour. The cycle can have at most one individually forced
vertex. For any pair one can realise equality as above and also
inequality by breaking an edge outside the odd path instead. A
forced leaf requires its neighbour to be forced to the leaf-edge
colour, proving the claim in this case.

With two neighbours they are nonconsecutive. Label the cycle
$0,1,2,3,4,0$ and let 5 see 1 and 4. Delete any one of $12,23,34$.
The remaining graph is connected bipartite. Properly colour it
and flip if necessary to satisfy the omitted rule. In all three
bipartitions $\{0,5\}$ occupies one side and $\{1,4\}$ the other.
Vertices 2 and 3 can each lie on either side relative to these
groups, and lie together after deleting $23$. Thus only pairs
across $\{0,5\},\{1,4\}$ can have fixed opposite values. All are
adjacent. In particular if the six-contact bound holds throughout
a failed singleton configuration, the four centres themselves
must support a four-cycle in the common **host** exterior, possibly
with a chord.

**Sharpness for changes confined to the original host rows.**
There are examples at six marked exterior contacts per $w$ where
no four adjusted rows inside their respective host neighbourhoods
can satisfy the two ranks and make even three cross pairs disjoint
on either sign. The examples themselves admit a two-vertex repair.

Use the small part, private pairs, events and linear control pairs
of [Opposite §3](Opposite.md#3-opposite-triangles-can-force-a-shared-contact-at-every-pair).
As before make one right vertex per cross pair, joined to its two
ends in the colour missing that pair. At each $w$ call the two
centres $0,1$ in order of their contact colours. Use four more
private right vertices $2,3,4,5$ local to $w$. On these local
indices take the following seven exterior edges.

| Edge | 01 | 12 | 23 | 34 | 40 | 51 | 54 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Colour | 0 | 0 | 1 | 0 | 1 | 1 | 0 |

Give the six contacts colours $0,1,0,0,1,0$ respectively.
For **every** displayed edge make an event at $w$ for the sign
opposite that edge. The local graph is a five-cycle with a second
copy of vertex 0. The four edges between centres over all four
layers form a four-cycle. The other right vertices occur in just
one layer, and the two centres of a layer share only its $w$ in
$W$. Thus the additional triangles are exactly the centre
triangles at the link and the specified exterior edges with
their $w$. They all split. The same control and safety proof
applies, using $4+16=20$ initial private pairs,
28 events, 27 event controls and five extra controls. Thus
$m=52$, $N=146$, $C=57$. The event traces have exactly their
two indicated host contacts at $w$, and miss the companion
contacts when they are near traces. In the top variant every
positive edge is therefore required even by the top tests alone.

Regardless of sign, any proposed row restricted to host contacts
labels each included point with the chosen colour and each omitted
one with the opposite colour. Independence and the event traces
force the seven rules. The only solutions in index order are
$010010,010110,011010$. For example, colour 0 at 1 forces 1 at
0 and 2, then 0 at 4 and 3, violating edge 34. Once 1 has colour
1, vertex 5 has colour 0, forcing 1 at 4 and 0 at 0.
Both centres are forced. This rules out separating any originally
missing pair in this model. As in Opposite, the two adjacent fresh
vertices with the shores as their rows still give a repair.
In particular the example certifies sharpness of the local
colour-forcing bound. The general repair question remains open.

## 5. Reproduction

Run `python3 -B RamseyRelative/Shared/coupling.py` from the repository
root. The script compares direct assignment, implication closure
and the two-walk criterion on all $3^{10}=59049$ four-variable
systems with absent or singly labelled edges and loops. On five
vertices it checks all 6,265 labelled triangle-free edge systems.
In 450 there is a pair whose values must differ. In none are
opposite values individually forced. For each of the three
nonbipartite shapes on six vertices it checks every edge colouring
for the adjacency conclusion. It also compares the direct system and the compressed two-block test for
every pair in ten actual signed hosts. The controls here take
all opposite edges. In each successful construction the script
builds all seven sites and verifies the exterior and triangle
condition. The rank bound for large outputs uses the proof in §3. The example builders
separately check the signed trace witnesses and compressed safety
bounds. For the six-contact variant the script enumerates the
64 local labellings and checks the forced colours at all four
vertices. [Checks.txt](Checks.txt) records the results.
