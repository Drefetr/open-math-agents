# Removable clauses and an exact two-edit threshold at arbitrary debt

This paper construction combines [31 §§2–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md)
and [32, TwoEdits §§2–4](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md). The new point is
to share the **whole marked core** between the two copies. Duplicating
the forcing clauses at a common root would destroy their removability.
We also give a common repair using only bare erasures.

**Theorem.** Fix integers $d\ge1$ and $g\ge0$. For all sufficiently
large $C$ there is a K₄-free noncolourable host of exact safe cap $C$
with the following properties.

* Every adaptive route deletes the same independent set of $d$ roots
  and stops. For **every** good signing on the common remainder $F$,
  the link formula for each root separately has exactly ten clauses,
  five of each sign. It is inconsistent but removing any single clause
  makes it consistent. The joint clause deletion number is $d$.
* On either sign, allowing at most one changed pair inside $F$, the
  maximum gain at independence cap $C$ is exactly $g$. This allows
  arbitrary new rows and arbitrary edges among the new vertices.
* A single choice of two old **bare** edges to erase, and the same
  new rows for both signs of every signing, gives gain at least $g+d$.
  The original $g$ new vertices and all their incidences are retained.

Thus for $g<d$ the exact edit cost for paying the debt is two, including
$d=3,g=2$ with all three links individually minimally inconsistent.
The assertion concerns the adaptive rule. In fact, replacing a root in
the deletion set by an endpoint of one of its clauses also allows
colourability, by removability. One cannot keep the uniqueness among
all small deletion sets from 32 under these hypotheses.

## 1. Shared cores and private vertices

Take $d$ disjoint copies of the marked core of 31 §2, one root in
each. Write $Q$ for the union, $D$ for the roots and $L=Q-D$.
On every core build the selector, groups, pattern sets and switches
of 31 §§2–3 **twice**, with private vertices $Y_0,Y_1$ respectively
aggregated over the cores. There are no edges between $Y_0,Y_1$.
Use equal parameters in both layers. The only triangles are in $Q$.
Choose every switch shore larger than the total nonswitch order in
one layer (including $Q$) plus $d+2$.

Let $k$ be the sum of the $d$ caps of 31 §3 in one layer and
$b=|Y_i|\ge k+2$. We use three facts.

1. The safe cap on $Y_i\cup Q$ is at most $k$ by addition.
2. Every $y\in Y_i$ belongs to a host-independent $k$-set
   $T_i(y)\subseteq Y_i$. In one copy the full pattern allows
   all extras, all markers and one vertex per internal pair. A proper
   pattern $P$ allows the prescribed shores, its extras, any maximum
   of $T[P]$ in the notation of 31, and its entire pattern set $Z_P$.
   These cover all private points. Use singleton patterns for the
   selector vertices and the empty pattern for shore zero. Take products
   across copies, using the full pattern as default $T_i^*$.
3. On $Y_i\cup L$ every independent row misses an independent $k$-set
   by taking the union of the responses of 31 §4. This argument still
   works after deleting any core edge outside the links. Indeed the
   only independence tests on two core points in that proof concern
   the signing on a link. The proper-pattern exchange uses just one
   core point, and the fallback still uses the intact link.

## 2. Outer classes and guards

Use 32, TwoEdits §2, indexing its auxiliary edges by the **private**
points only. In detail, enumerate $Y_i=\{y_{i,s}:1\le s\le b\}$.
Start a target set $Z$ with $b$ disjoint edges. For every **host
nonedge** within $L$ add one further target seeing just its two ends
before class contacts. These guards include pairs in different cores.
Additional targets will see just one root or no core point at all.
There are no other edges within $Z$ or from $Z$ to the layers.

Give every target $z_t$ a private label $t$, and add $g$ free labels.
Write $m=|Z|+g$. Make independent classes $U_i=\{u_{i,t}\}$ of
size $m$, joined across classes exactly at unequal labels. A private
class point sees its own target. Each $u_{i,t}$ also sees a set
$B_{i,t}\subset Y_{1-i}$, namely $T_{1-i}(y_{1-i,s})$ for labels
of the two ends of auxiliary edge $s$, and $T_{1-i}^*$ otherwise.
These are all the outer edges. They are bare, since target contacts
in $Q$ are independent, targets miss the private layers, and adjacent
class points have disjoint prescribed sets and distinct labels.

Set $C=m+k$. If a safe set meets just class $U_i$, its points in
$U_i,Z,Y_{1-i}$ together with the number of unused free labels in
$U_i$ total at most $m$. Each selected target costs its own label.
Each selected $y_{1-i,s}$ costs both end labels of edge $s$, at least
one of which is uncharged since that edge is bare. The remaining
$Y_i\cup Q$ contributes at most $k$. With both classes or neither,
the bound even allowing $g$ extra points is
$$
             2+|Z|-b+2k+g\le C.
$$
Here summing both inner bounds can count the core twice. Equality
in the ambient cap is witnessed by $U_i\cup T_i^*$.

Before adding root targets let $h$ count all vertices so far. Add $10h$
targets per root with their labels and class points. All new class
contacts in the private layers miss the core. Live vertices lie in
the cores, and every remaining root is live by minimising a witness
in its intact core. Other live points have both marked and bare degrees
at most $h$. Thus both scores of 31 §5 strictly prefer roots to all
nonroots until deletion of the last root makes the remainder colourable.
The disjoint link formulas are exactly those of 31 §2. Arbitrarily
many further targets with no core contacts attain every larger cap.

## 3. Why one edit cannot increase the gain

Fix a signing and a sign. Consider any legal extension. Every new
row must be independent on the edited old side and hit every old
independent $C$-set, called a top. Two intersecting rows cannot be
adjacent and hence must jointly hit every independent $(C-1)$-set.

First suppose the edit is within $L$. A host nonedge cannot be added
because of its guard. Inserting an opposite link edge makes a triangle
by 31 §6. Erasing a present link edge produces an old independent
$(C+1)$-set. Indeed 31 §6 uses its opposite centre and the full
selector pattern to gain one on that core. Complete with defaults
on the others and all of $U_i$. For insertion of an opposite **nonlink**
edge the responses of §1(3) are still independent, since the only
two core points used in a single component form an opposite link
edge. For a nonlink erasure use §1(3) directly. Thus both classes
are compulsory for each row, since missing $U_i$ would miss a top
obtained from that layer's disjoint response together with $U_i$.

Otherwise at least one of $U_i\cup Y_i\cup L$ is unchanged internally,
forcing a contact $u_{i,t}$ there. If its incidences with $B_{i,t}$
are intact, the row misses that set and must meet $U_{1-i}$ by the
top $U_{1-i}\cup B_{i,t}$. This top survives any legal single edit.
Pairs of class points share a neighbour in the opposite class,
each private point has two distinct opposite-class contacts, and
pairs in $B_{i,t}$ share $u_{i,t}$. If an incidence with $B_{i,t}$
was erased, both layers with their respective classes are unchanged
internally and both contacts are again compulsory.

In particular an insertion between $u_{i,t}$ and $y\in Y_i$ is
illegal since at least one of the two opposite-class neighbours of
$y$ has label different from $t$. This explains why crossing from
the shared core to one private layer does not lose the other test.

Now apply the projection argument of 32, TwoEdits §§3a–3b verbatim.
Its only required tops and near sets use class points, prescribed
private sets and at most one target, so the new core guards do not
affect it. In brief, without a cross erasure the class projections
are the same singleton. For label $t$ take the two nears
$(U_i-\{u_{i,t}\})\cup B_{1-i,t}$. They are disjoint. Both are
missed unless a class-to-private edge was erased, when one direction
still works for every row of that label. For a private label $t$, its target $z_t$
is excluded by at least one class contact. Adding $z_t$ to a missed
near gives a missed top. A new edge at $z_t$ can spoil at most one
direction and then neither incidence was erased. Repeated free labels
give intersecting rows missing a common near. After erasing $u_{0,p}u_{1,q}$ the only nondiagonal
possibilities are
$$
 (\{p,q\},\{q\}),\quad(\{p\},\{p,q\}),\quad(\{p\},\{q\}).
$$
Every singleton must be free by the target completion, and two rows
sharing a singleton on one side miss a common near using the default
set. Charge these three types respectively to $q,p,p$ and diagonals
to their label. This injects the new vertices into the free labels.
Conversely the $g$ independent new vertices with rows
$\{u_{0,t},u_{1,t}\}$ at free labels work unedited by §2.

## 4. Two common erasures

In each layer choose $d$ distinct switches, one per core. In the first
erase one edge $uv$. Give all $d$ additional vertices the contacts
$u,v$. On switch $j$ for $2\le j\le d$ fix a point $w_j$.
Vertex $j$ sees the entire opposite shore and every other additional
vertex sees just $w_j$ there. Take the union of the two layer rows
for each vertex. These rows are independent after the erasures and
all new vertices are mutually nonadjacent.

If $r$ of the additional vertices occur in an independent set, each
layer $Y_i\cup L$ contributes at most $k-r$. An empty switch or a
switch using both ends of the erased edge already suffices by the
shore size choice, since in the latter case at most two points of
that switch occur. Otherwise a single shore is occupied per switch
and the nonswitch bound of 31 §3 holds. For $r>0$ the first switch
loses a point on either shore. For $r\ge2$ each selected $j\ge2$
excludes $w_j$ and the whole opposite shore, losing at least one
more unit per such $j$. This proves the bound including $r=0$.

The counts in §2 now use $k-r$ instead of $k$. They pay for the $r$
vertices as well as any selected free rows, whose class charges are
unchanged. This verifies the cap directly on the output. The argument
gives an exact edit threshold for this family, with no universal
two-edit bound or unrestricted Ramsey comparison implied.

## 5. A limit on iterating the two-class construction

Here is a second, independent reason that repeating this outer layer
need not increase the edit cost. It works even with a much stronger
inner obstruction.

**Proposition.** In the outer construction of §2 or 32, TwoEdits §2,
suppose $b\ge k+5$ and the two enumerations and covering sets
$T_i(y_{i,s})$ agree under the copy identification. If $k$ does not
divide $b$, **two cross erasures** give at least $g+1$ vertices,
retaining the $g$ free rows, on both signs at once. The same holds
whenever the directed graph below has a point with more than $k$
predecessors by paths. No assumption about the inner edit price is
needed.

On the $b$ indices draw $s\to t$ when $y_{i,t}\in T_i(y_{i,s})$.
Every index points to $k$ indices including itself. If no index has
more than $k$ predecessors by paths, each sink strongly connected
component has size exactly $k$. Indeed it contains all its outgoing
neighbours, and the whole component reaches each of its members.
No outside index reaches it. Every index reaches a sink component,
so these components partition the indices and $k$ divides $b$.

Choose $s$ with more than $k$ predecessors and let $p,q$ be the two
private labels of auxiliary edge $s$. Erase $u_{0,p}u_{1,q}$ and
$u_{0,q}u_{1,p}$. The four endpoints form the new row. Keep all new
vertices mutually nonadjacent. When both classes occur there can now
be at most four class points. Thus with both or neither the count
$4+|Z|-b+2k+g+1\le C$ suffices.

With just $U_i$ represented, the count in §2 remains valid. Suppose
the extra vertex occurs and write $A$ for the indices selected in
$Y_{1-i}$ (in 32 use $X_{1-i}$). Then $|A|\le k$. Both labels of
$s$ are absent, as are both labels of any $v$ pointing to a member
of $A$. For each such auxiliary edge at most one label is charged
to a target. If the edge index is outside $A$, the other label is
spare, paying for the extra vertex. Otherwise $s\in A$ and $A$
contains all predecessors of its members, a contradiction.
This argument uses just the outer bare edges and the layer ranks.

In §1 the oversized switches give $2k<b<3k$ (the private nonswitch
count exceeds twice its cap contribution already from the pattern
sets). In 32, TwoEdits §1 the inner construction at gain zero gives
$b=3k+75d$ with $k>75d$. Thus both admit this repair with matched
enumerations. For higher edit lower bounds on the next vertex from
this symmetric architecture one must at least address the case where
the index graph partitions into isolated $k$-sets, or change the
outer construction.
