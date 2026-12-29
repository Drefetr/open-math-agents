# Keeping a prescribed pair can cost exactly two extra old changes

**Theorem (paper).** For every sufficiently large integer $C$ there is a
finite K₄-free noncolourable host of exact safe cap $C$ on which every
adaptive route deletes the same three mutually nonadjacent roots in some
order and stops. For every good signing on the resulting $F$, each full
root link is the two pentagons of 31, with signs $01010$ and $10101$ up
to inversion at that root. Each formula is minimally inconsistent.

There is a fixed prescribed unedited gain of two, with new labels
$0,2$, working on **both sides of every such signing**. Fix any of
these sides. The minimum number of toggled unordered pairs inside $F$
for a triangle-free gain of three at independence cap $C$ is as follows.

| Requirement | Minimum |
|---|---:|
| Free choice of all three new vertices | 0 |
| Keep either specified one of the two rows | 0 |
| Keep both specified rows and their mutual nonedge | 2 |

A kept row fixes the contacts with $F$. In the last line both contacts
of the third vertex to the pair are free. Even allowing the mutual
edge to be reselected would make no difference, since the rows
intersect. The lower bound allows all old insertions and erasures.
The two changes attaining it are common bare erasures. In particular
the theorem separates two ways of using a successful pair. The host
satisfies the unrestricted two-old-pair question positively.

## 1. Two private copies, one pair of new vertices

Use [36, Walk §§1–4](../36-synthesis/Walk.md) with $d=3,g=0$, modifying
the private sets **before** building its outer classes. For the inner
construction and sender input see
[31, README §§2–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md)
and [Forced §1](../../DegreeThree/Forced.md). We use the following
parts of that paper argument.

* $Q$ is the disjoint union of three marked cores of 31 §2. Each has
  its own root and sender apparatus. Let $D$ be the roots, $L=Q-D$.
  Each core is K₄-free and noncolourable but becomes colourable
  on deletion of its root. In every such colouring the full link
  has the signs in the theorem. No other triangles occur in the host.
* There are two private sets $Y_i^0$ from Walk §1, $i=0,1$, with
  no edges between them. Write $b_0$ for their common size and $k_0$
  for the sum of the three inner caps. We have $b_0\ge k_0+2$.
  A safe set on $Y_i^0\cup Q$ has size at most $k_0$. Host-independent
  $k_0$-sets inside $Y_i^0$ cover it. On either signed side of
  $Y_i^0\cup L$, every independent set misses an independent
  $k_0$-set. These are the three assertions in Walk §1.
* Use the oversized switch shores of Walk §1. In particular each shore
  exceeds the total nonswitch order in that inner layer, including
  $Q$, by more than two.

Append to each $Y_i^0$ a separate graph $P_i$ with isolated point
$1_i$ and path $3_i,4_i,5_i,6_i$ in that order. It has no contacts
with any earlier points. Set
$$
 Y_i=Y_i^0\cup P_i,\qquad b=b_0+5,\qquad k=k_0+3.
$$
The safe cap bound on $Y_i\cup Q$ becomes $k$ since these path
edges stay bare. Use the triples $\{1,3,5\}$ and $\{1,4,6\}$ in
the indicated copy to cover $P_i$. Taking products with the old
cover gives host-independent $k$-sets $T_i(y)\subseteq Y_i$ through
each $y\in Y_i$ and a default $T_i^*$ of size $k$.

The **new** vertices $0,2$ are outside the host and common to both
copies. Prescribe no edge between them and rows
$$
 R_0=\bigcup_{i=0}^1\{1_i,6_i\},\qquad
 R_2=\bigcup_{i=0}^1\{1_i,3_i\}.
$$
In either layer this completes $P_i$ to the seven-cycle in cyclic
order $0,1_i,2,3_i,4_i,5_i,6_i$. Every independent subset of this
cycle misses an independent triple. In fact it extends to a triple,
since two closed neighbourhoods cover at most six vertices and the
cycle has independence three. Translate the triple by one. Thus the
third assertion of Walk §1 holds on the enlarged single layer
$Y_i\cup L\cup\{0,2\}$ **after adjoining the prescribed pair**.
The cover used to form the classes still lies entirely in $Y_i$.

## 2. The host, the route and the counting bound

Complete the construction as in Walk §2 with the new $Y_i,b,k$.
Enumerate each $Y_i$ by $1\le s\le b$. The target set $Z$ has $b$
disjoint auxiliary edges, one guard for each host nonedge in $L$
seeing just its ends before class contacts, and the root and padding
targets described below. All
targets are distinct, one private label $t$ per target $z_t$, with no
free labels. Put $m=|Z|$ and $C=m+k$. The independent classes
$U_i=\{u_{i,t}\}$ are joined across at unequal labels. Each
$u_{i,t}$ sees $z_t$ and the entire prescribed set
$B_{i,t}\subseteq Y_{1-i}$. This is $T_{1-i}(y_{1-i,s})$ for either
end label of auxiliary edge $s$ and $T_{1-i}^*$ otherwise. These are
all the outer edges. In particular no target sees a private point,
and neither new vertex has class or target contacts.

All outer edges are bare. Auxiliary partners have distinct labels
and no core contacts. Adjacent class points have distinct targets
and disjoint prescribed sets. A target sees independent core points
and two nonadjacent class points with no core contacts. The
$B_{i,t}$ are host-independent. These checks also leave all edges
of the $P_i$ bare. Adding the prescribed pair to either terminal
side produces no triangle, since each row is independent there and
the new vertices are nonadjacent.

For a safe set meeting only class $U_i$ among the classes, its points
in $U_i,Z,Y_{1-i}$ together number at most $m$. Each selected target
costs its own missing label in $U_i$. Each selected private point of
index $s$ on the opposite layer costs both labels of auxiliary edge
$s$, at least one still uncharged since that edge is bare. What
remains is in $Y_i\cup Q$ and contributes at most $k$. With both
classes or neither, there are at most two class points, at most
$m-b$ targets and at most $2k$ points from the layers and cores.
Thus $2+m-b+2k\le C$. The host-independent set $U_i\cup T_i^*$
attains $C$.

The same accounting applies to **independent** sets for the positive
constructions below. The class and target edges used in the count stay fixed.
It suffices that the restriction to each $Y_i\cup L$ with **all**
new labels have independence at most $k$. The two layer bounds
may double count shared points in the both-or-neither case. The
prescribed pair satisfies the requirement, by the seven-cycle and
the original $k_0$ bound.

For the adaptive choices, let $h$ count the host before the root and
padding targets. Add $10h$ targets per root, each seeing just that
root before its class contacts. Extra padding targets with no core
contacts realise every larger $C$. Only the cores carry marked
edges. The full host has no good signing and deleting all roots
leaves a good signing, with independent choices in the three cores.
Every remaining root is live by minimising an edge witness inside
its intact core, which becomes colourable off that root. No point
outside the cores is live. Each surviving root has bare degree at
least $10h$ into the remainder. Every other live point has both
bare degree there and marked degree into the live set at most $h$.
The two trials in
[Trace19, route_suffix](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
maximise $2d_m+4d_b$ then $3d_m+2d_b$, respectively, in the notation
of 31 §5. Both choose a root. With two or more roots remaining the
first trial fails because another intact core survives. This consumes
no deletion. The second trial deletes one root and leaves a bad
remainder. With one root remaining the first trial succeeds and
stops. The size and energy conditions at a live witness follow as in
`trace_floor` there, for example with the order and excess floors
$20,16$ of [Intrinsic20](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean).

All new host contacts at roots are bare, so the full marked-neighbour
links remain exactly those of 31 §2. The first cycle forbids spoke
sign 0 at the shared point by successive propagation, the second
forbids 1, up to inversion. Removing any clause leaves one intact
cycle with a tree attached. Give the closing edge of the intact cycle
equal endpoint spoke signs opposite its edge sign and alternate along
the other four edges. Extend by alternating on the tree. This proves
all ten single removals, with five clauses of each sign.

## 3. Reselecting one row suffices unedited

Keep vertex $0$ with its prescribed row. Each $P_i$ with $0$ now
induces a six-vertex path. Add $X,Y$ with edge $XY$, neither adjacent
to $0$, with respective contacts $\{1_i,5_i\}$ and $\{3_i,6_i\}$
in each copy and no others. The rows are independent and disjoint.
Removing the first row from the path leaves the edges $0\,6_i$ and
$3_i4_i$. Removing the second leaves $0\,1_i$ and $4_i5_i$.
Either remainder has rank two and at most one of $X,Y$ can be taken.
Thus the local bound is three, giving the output bound of §2.
Reflection exchanging $0,2$ and swapping $3_i,6_i$ and $4_i,5_i$
gives the analogous construction keeping $2$.

## 4. Keeping both rows defeats every single old toggle

Fix either side of any terminal signing. Adjoin the prescribed pair.
Suppose there is an extension by a third vertex with at most one edit
inside $F$. Its row $A$ on $F\cup\{0,2\}$ must be independent after
the edit and hit every independent $C$-set there. The graph before
adding the third vertex must itself be triangle-free with independence
at most $C$. We give the modified Walk §3 argument, including the
cases in which the shared points matter.

**Edits inside $L$.** A host nonedge has a guard, so cannot be
inserted. For a link edge $xy$, in its **own core** there is a common
neighbour off the root on the sign opposite to $xy$. Otherwise flipping
$xy$ would keep the remainder of this core well signed. An assignment
after removing just its clause must violate that clause, hence would
work after the flip, colouring the whole core. This contradicts
noncolourability of that single core. Thus inserting an opposite link
edge creates an old triangle. For an erasure of a present link edge,
use the opposite centre $z$ and 31 §6, “Erasing the original clause”.
The full selector pattern, all extras and the triangle selector for
$xyz$ with $x,y,z$ give one more than that core's cap after erasure.
Complete by defaults on the other cores of one layer, a triple in
$P_i$ and all of $U_i$. This gives $C+1$.

For a nonlink erasure the disjoint response in Walk §1(3) still
works. In 31 §4 the only use of row independence on two core
points is to obtain a missed opposite link edge. For an insertion
of an opposite nonlink edge, the response remains independent since
the only two core points it ever uses in a single core form an
opposite link edge. Between cores all insertions were guarded.
Consequently in each enlarged layer there is an independent
$k$-set missing $A$, by multiplying the response by a missed
seven-cycle triple. If $A$ missed $U_i$ too, adjoining $U_i$ would
give a missed $C$-set. Both classes are compulsory.

**Edits elsewhere, or none.** At least one set
$U_i\cup Y_i\cup L\cup\{0,2\}$ is internally unchanged. Indeed
their overlap is $L\cup\{0,2\}$, and no pair at $0,2$ may be edited.
The same missed-set argument forces a contact $u_{i,t}\in A$.
Unless an incidence to $B_{i,t}$ was erased, $A$ misses $B_{i,t}$.
The set $U_{1-i}\cup B_{i,t}$ remains independent. Insertion
inside a class is barred by a common opposite-class neighbour, and
within $B_{i,t}$ by $u_{i,t}$. Each $y\in Y_{1-i}$ has two
distinct neighbours in $U_i$ from its auxiliary edge, one with label
different from any specified label of $U_{1-i}$. Hence insertion
between $U_{1-i}$ and $Y_{1-i}$ is barred too. The displayed
$C$-set forces the second class. If an incidence to $B_{i,t}$ was
erased, both enlarged layers with their own classes are internally
unchanged, forcing both directly.

**Projection.** With no cross erasure, $A$ meets both classes at
the same single label $t$. The two sets
$$
 (U_i-\{u_{i,t}\})\cup B_{1-i,t},\qquad i=0,1,
$$
are disjoint independent $(C-1)$-sets by the preceding common
neighbour tests. The row misses both unless a prescribed incidence
was erased, in which case it still misses one. At least one of the
two contacts to $z_t$ survives, excluding $z_t$ from the row.
It completes a missed set to size $C$. Indeed an insertion at
$z_t$ can spoil only one direction, in which case both sets were
missed. Here it matters that the $B$ sets use only private old
vertices, even when their local triples use $1_i$.

If a cross edge was erased, some class projection is still a
singleton $\{t\}$. Two projections each of size at least two
would require at least two deleted unequal-label pairs. Say the
singleton is on $U_i$ and take any opposite contact $u_{1-i,s}$.
Then
$$
 (U_i-\{u_{i,t}\})\cup B_{1-i,s}\cup\{z_t\}
$$
is an independent $C$-set missed by $A$. The target has no private
contacts and all incidences from the indicated class points to
their targets and prescribed sets are intact. This exhausts
zero and one edit.

## 5. Two erasures keeping the pair

In each layer erase a single switch edge $u_iv_i$ of 31. The third
row consists of the four endpoints with no adjacency to $0,2$.
It is independent after erasure. Within each original layer, a set
using both ends of the erased edge has at most two points in that
switch. By the shore size choice it falls below $k_0$ even allowing
all nonswitch points. Every other independent set there was already
independent before erasure and has size at most $k_0$. Equality
requires a full shore of every switch by 31 §3 and therefore hits
$\{u_i,v_i\}$. This pays for the third vertex whenever selected.
The completed seven-cycle contributes at most three more in each
layer. Section 2 now proves the global cap. This uses the two common
erasures of Walk §4 for a single additional vertex.

## 6. A second separation on a related family

**Corollary (paper).** For every sufficiently large $C$ there is another
host with the same live-route and full-link conclusions, and a common
unedited pair gain, for which the minimum cost of gain three is **one
by insertion and two by erasures only**. This holds on either side of
every terminal signing, even with all new rows and edges free. Both
prices are attainable keeping the exhibited pair.

Start afresh from [Walk §§1–4](../36-synthesis/Walk.md) with $d=3,g=2$,
without the paths or prescribed cycle vertices of §§1–5 here. Choose
two distinct cores. Omit **every guard between these two cores**,
together with its label and class points, before the score adjustment.
Keep all other guards. Use $Y_i,b,k$ as in Walk §1, $m=|Z|+2$, and
$C=m+k$. Add root and padding targets as in §2 above, recalculating
$h$ on the smaller construction. All arguments on markings, liveness,
adaptive choices and links apply as before. None uses these guards.

Each of the two free labels $t$ gives one new row
$\{u_{0,t},u_{1,t}\}$. Make the new vertices nonadjacent. These
rows work by §2's count with the two free labels restored. In the
one-class case each selected new vertex charges its own missing
free label, disjoint from all target and auxiliary charges. With
both classes or neither use $2+|Z|-b+2k+2\le C$. A full class
with the corresponding default attains $C$.

Choose $u,v$ in $L$, one from each designated core. On the chosen
side with this pair extension, write $N(u),N(v)$ for the open
neighbourhoods **before** any edit. They are disjoint and there is
no edge between them. Indeed the neighbours of each point lie in
its own core, its two copies of private auxiliaries, and its incident
guards. No class point or free vertex is a neighbour. Between the
two groups of core and private vertices there are no edges. Guards
are mutually nonadjacent and miss every private vertex. A guard
at one point cannot meet the other point's core by our omission
of the entire set of guards between these cores. This last check
excludes paths of length three as well as common neighbours.

Insert $uv$ and give the third vertex row $N(u)\cup N(v)$.
There is no triangle, since the two neighbourhoods were individually
independent, neither contains $u$ or $v$, and the insertion itself
has no common neighbour. Any independent $C$-set before insertion
missing the row must contain both $u,v$ by maximality. It cannot
survive the insertion. This proves the cap and uses the same old
insertion on all sides, with the row evaluated on the chosen side.

For the erasure lower bound fix an arbitrary proposed triple, with
zero or one erasure. Every row must be independent and hit all
independent $C$-sets. Each row must meet both classes by §4's
argument applied to the original layers of Walk. For an erasure in
$L$ the link case violates the cap, and otherwise the disjoint
response still works. For an erasure elsewhere use an intact layer
and the opposite prescribed set. These deductions used the guards
only to exclude insertions, which are absent here.

With no cross erasure every row projects to the same singleton on
the two classes. Private labels are excluded by the target completion
of §4. Two rows of the same free label intersect and miss a common
independent $(C-1)$-set from the two directions in §4, using a
direction whose incidence to the prescribed set is intact. Their
intersection forbids a new edge between them, so the missed set
would violate the cap. This allows at most two rows.

After erasing $u_{0,p}u_{1,q}$ with $p\ne q$, the only projection
pairs besides diagonals are
$$
 (\{p,q\},\{q\}),\qquad (\{p\},\{p,q\}),\qquad
 (\{p\},\{q\}).
$$
In fact all unequal-label pairs in the Cartesian product must
equal $(p,q)$. Every singleton projection must be free by the
target completion in §4. For a singleton $\{t\}$ on side $i$
the opposite projection contains a free label in each displayed
case and on a diagonal. Thus every such row misses
$(U_i-\{u_{i,t}\})\cup T_i^*$, since the opposite free point sees
that default. Two rows sharing a singleton on the same side cannot
coexist, again by intersection and the missed $(C-1)$-set. Charge
a diagonal to its label and the displayed cases to $q,p,p$
respectively. Repeated charges would share a singleton on the
same side, using side 1 for $q$ and side 0 for $p$. This still
allows at most two rows.

Finally erase one switch edge per layer and give the third row
their endpoints as in §5. The resulting single-layer bound pays
for the third vertex, and the free charges still pay for the pair.
Hence two erasures suffice. This corollary compares insertion and
erasure prices. It makes no claim that a mixed two-toggle choice
beats every pair of erasures.

## 7. Prescribing the three link types

Both constructions work with **any ordered choice, with repetition,**
of the four signed links in [Host §1](Host.md) in place of the three
copies of the two-pentagon link. This prescribes one type per root,
up to independent inversions, for every good terminal signing.
Here is why no symmetry of the two pentagons is needed.

For each type take its cone, a fresh reference edge and the separate
distant senders of 31 §2, imposing equality or inequality with the
reference as indicated at each link edge. The cone is K₄-free since
the link is triangle-free. No sender touches the root. The two signals
are at distance at least four within a sender, and the interiors have
no contacts between senders. Any clique involving an interior point
therefore lies in its sender. The prescribed signing extends away from
the root and the link forces failure at the root. Removing edges
outside all triangles preserves these facts. In particular all the
spokes are marked and no extra marked neighbour appears.

For each disjoint core build two copies of its private vertices, with
identical parameters within the pair. Different cores may have
different sizes. The selector counts of 31 §§2–3 use only the core
order, its triangles and the fact that the root is absent on the
side. In the disjoint response of 31 §4 the only link argument is that
an independent set on one sign cannot cover every opposite link edge,
since this would solve the formula. The common centre and excess set
in §4 above use precisely single-clause removability and failure of
the individual core. These properties hold for all four types. Sum
the new caps and orders and choose switch sizes as before, then add
the outer classes and recalibrate the scores. Thus the paper results
allow all four types. The construction uses disjoint links by choice.
The validator imposes no such condition.

## 8. Scope

All live-host assertions here are paper deductions using the cited
sender, selector and adaptive results. The local path and cycle can
be checked directly without constructing the senders. No new
kernel result is asserted. It remains open whether an unedited pair
on some side always implies a gain of three on some side with up to
two old toggles and **all** new incidences free. The stronger demand
to keep some successful unedited pair is also distinct from the
prescribed-pair question answered here.
