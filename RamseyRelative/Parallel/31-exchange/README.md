# 31 · A removable spoke clause need not give an induced extension

**Follow-up.** [Two.md](Two.md) gives a different family requiring exactly
**two** old pair changes. Even arbitrary additions without erasures fail
there. The one-change optimum below concerns the original family.

**No.** For every sufficiently large exact safe cap $C$ there is a finite
K₄-free noncolourable host with a strict first payment maximiser $a$.
Deleting $a$ terminates the walk. For **every** good signing of the
remainder $F$, all ten link clauses are individually removable, five
of each sign, yet on **each** side $H$ we have
$$
 \forall A\subseteq F\text{ independent in }H,\qquad
 \alpha(H[F\setminus A])=C.                                      \tag{1}
$$
This includes rows using no original neighbours. Both sides are connected.

**One old pair change is optimal.** There is a common old nonedge
whose addition, followed by restoring just the bare spokes, works for
both sides of every signing. This keeps every old edge. There is also
a one-erasure repair with two new contacts. Conversely no triangle-free
spanning subgraph of the host achieves the cap, even with arbitrary
choices of its old and new edges. Thus it matters whether the old side
must stay induced or one can add old edges.

The proof is on paper. A binary choice at each auxiliary vertex lets us
answer any proposed row. One case uses a missed link edge. The other cases use
auxiliary vertices, with at most one substitution or a return to the link.
All witnesses are in the same old graph.

## 1. What survives a failed clause

All markings refer to the ambient host $G$. A safe set contains neither
a bare edge nor a triangle. Fix a signing splitting every triangle on
$F=V(G)-a$. Each side contains all bare edges of $F$ and its own signed
edges. It is triangle-free, and its independent sets are safe. For a
new neighbourhood $A$, triangle-freeness requires exactly independence
of $A$ on that side. The cap additionally requires that $A$ meet all
independent $C$-sets on it.

Let $B,M$ be the bare and marked neighbours of $a$. The bare neighbours
are isolated in its link. With sides $H,\bar H$, use $U\subseteq M$ for
the spokes assigned to $H$. Suppose the full formula is inconsistent
and deleting just the $H$ clause on $xy$ permits $U$. Then $x,y\in U$,
$H[U]$ has exactly that edge and $U$ covers **every** opposite link edge.

* $W=B\cup U$ hits every independent $C$-set in $H$. A miss could
  take $a$ safely, since its link trace has no edge of either sign.
* $\bar W=B\cup(M\setminus U)$ is independent in $\bar H$. Every
  independent $C$-set missing it there contains $x,y$. Safe insertion
  must fail and $xy$ is the only possible link edge in the trace.
* For $h=x,y$, $R=W\setminus\{h\}$ is independent in $H$. Every miss
  contains $h$ and a vertex $z\in M\setminus U$ with $hz$ opposite.
  This is the only way a link edge can survive in that trace.

These deductions use all the remaining clauses as in [Joint §3](../../Traces/Joint.md)
and [19 §1](https://github.com/Drefetr/open-math-agents/blob/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke/README.md).
For either retained row $R$ in its side $J$, write $\mathcal S$ for its
missed independent $C$-sets. Augmentation is possible exactly when there is an independent
set in $F\setminus N_J[R]$ meeting every member of $\mathcal S$. The same
test works after arbitrary releases, with the misses recomputed.

Here is a general necessary condition. If no augmentation works,
$\mathcal S$ is nonempty and its intersection $K$ lies in $N_J(R)$.
Otherwise one point suffices. For $t\notin R$ with exactly one
neighbour $k$ in $K$, the independent set $N_J(t)\setminus\{k\}$
hits all the misses. Indeed a miss avoiding it could swap $k$ for $t$,
contradicting the definition of $K$. Restrict this set to points actually
on misses. Failure forces a path $k,t,z,r$ with $z$ on a miss and
$r\in R$. This permits $t$ outside the original link. Section 6 gives a
stronger obstruction in the constructed family, including one private
maximum immune to every augmentation of each indicated row.

## 2. The core and the auxiliary graph

Use a finite core $D$, with $q=|D|$ and $\ell$ triangles, as follows.

* $D$ is K₄-free, every edge is marked, $D$ has no good colouring, and
  $D-a$ has one. Here good means no monochromatic triangle.
* The link of $a$ consists of the two cycles
  $(0,1,2,3,4)$ and $(0,5,6,7,8)$, each closed back to 0.
  In the listed cyclic orders their edge signs in every good colouring
  off $a$ are $01010$ and $10101$, up to simultaneous inversion.

Start with the cone over these cycles. Use the distant equality and
inequality senders of [Forced §1](../../DegreeThree/Forced.md) to
prescribe each link edge relative to one fresh reference edge. Use
separate interiors, no attachment at $a$. Endpoint distance at least
four between the signals prevents a private vertex seeing both signals.
Any triangle or larger clique involving a private vertex lies within that
sender. The prescribed colouring therefore extends off $a$, and there
is no K₄. Delete edges in no triangle, which changes no triangle constraint.
This is the first forcing step of 19 §4. One can equally use the entire
core $D$ there, with both legs at every opposite centre blocked, since the
construction below adds only bare edges.

Normalise by global inversion. If spoke 0 receives sign 0, the first
cycle propagates alternating spoke signs and fails at the closing edge. Sign 1 fails on the second. Removing
any edge clause leaves an intact odd cycle with a tree attached. Alternate
spokes around that cycle except for an equal pair opposite the closing
edge colour, then properly two-colour the attached tree from the shared
point. This satisfies every remaining clause. Thus $D$ is noncolourable
and all ten removals work. The extension obstruction below actually needs
only the first bullet. Inconsistency on every signing follows since a
solution would colour $D$.

**Auxiliary graph $T$.** Use the triangle selector from
[Release](../../Traces/Release.md) and 19 §4. For each $v\in D$ add
a marker $p_v$ adjacent to $v$. For every triangle $Q$ of $D$, add a
leaf $y_Q$ adjacent to its three markers. On a full binary tree with
these $\ell$ leaves, put an adjacent pair at each internal node. One
member sees all the leaves of its left child subtree and the other sees
all those of its right child subtree. There are no further incidences.
Write $T$ for the graph induced by the new vertices, $m=q+\ell+2(\ell-1)$
for its order. Only markers have core contacts. All added edges are bare
by the disjoint child lists and the single core contact at each marker.

Among leaves and internal pairs one can take at most
$\ell-1+\mathbf1_{\text{some leaf}}$. Indeed $j>0$ selected leaves
branch at exactly $j-1$ nodes in their spanned subtree, losing those
pairs. Selecting a leaf in a safe set empties at least one core–marker
pair, since its three markers are unavailable and its whole triangle
is forbidden. Thus the safe cap on $D\cup T$ is at most $q+\ell-1$.

Write $L(Q)$ for the leaf of $Q$, one compatible member of each internal
pair and the markers outside $Q$. Then $|L(Q)|=q+\ell-3$ and the only
host edges of $L(Q)\cup Q$ are the three edges of $Q$. In particular,
for a link edge $xy$ opposite to the chosen side,
$L(axy)\cup\{x,y\}$ attains the bound independently on that side.

## 3. Make the cap attainable away from any row

Use $T$ also for its vertex set. Order it with $p_a$ last. Fix integers
$$
 b\ge m+2q+2,\qquad c=bm+q+\ell-1 .
$$
For each $t\in T$ form a group $G_t=\{t\}\cup E_t$ with $b$ fresh
points in $E_t$. These points have no initial edges. For each **proper**
subset $P\subsetneq T$ let $t_P$ be the first element of $T\setminus P$.
Create an independent set $Z_P$ of
$$
 z_P=c-b|P|-\alpha(T[P])\ \ge\ b+q+\ell-m                         \tag{2}
$$
new vertices. This definition uses a finite graph already specified.
There are no edges between different $Z_P$.

Assign one vertex of $Z_P$ to each core point, and all surplus vertices
to $a$. Join each vertex to its assigned core point $v$ and to **all**
of $G_{t_P}$, with the following exception. If $t_P=p_v$, omit just
the neighbour $p_v$, retaining every point of $E_{t_P}$. This exception
applies to every vertex assigned to $a$ when $t_P=p_a$.

Let $s=q+(b+1)m+\sum_{P\subsetneq T}z_P$ be the order so far. For each
$t$ append a switch, a complete bipartite graph on shores $D_t^0,D_t^1$
of equal integer size $k_t>s+2$. Switches have no edges to one another.

* Join every member of $G_t$ to all of $D_t^0$.
* Join every member of $Z_P$ to all of $D_t^{1-\mathbf1_{t\in P}}$
  for each $t$.

This finishes $G$. Define
$$
 k=\sum_t k_t,\qquad C=k+c,\qquad N=|G|-1=2k+s-1 .
$$
Choosing one shore in each switch gives a pattern $P$ of coordinates
choosing shore 1. Denote the union of those chosen shores (including
shore 0 at the other coordinates) by $D(P)$. Among the groups, precisely
$G_t$ with $t\in P$ avoid $D(P)$. Among pattern sets, only $Z_P$ does,
and for $P=T$ there is none.

**Check of markings.** Each vertex of $Z_P$ has an independent
neighbourhood. Its group is independent, the one possible adjacency
from the core point into that group was excluded, and at $t_P$ it sees
shore 1 while the group sees shore 0. The chosen switch contacts use
only one shore per coordinate. Away from the pattern sets, no outside
point meets both shores of a switch and the only remaining external
neighbours of a switch are in one independent group. Hence all new
edges are bare. The only triangles are those of $D$, and $G$ is K₄-free.
In particular $B$ consists exactly of $p_a$ and all vertices assigned
to $a$. The marked link at $a$ is unchanged.

**Safe upper bound.** Missing a switch altogether gives at most
$k-\min_t k_t+s<C$. Otherwise a safe set uses one shore per switch,
possibly partially, since switch edges are bare. Its nonswitch part
has size at most $c$ by the following two counts.

* For $P=T$ use the selector bound in §2 plus $bm$ extra points.
* For $P\subsetneq T$ the groups contribute at most
  $b|P|+\alpha(T[P])$. Core points together with $Z_P$ contribute
  at most $z_P$ by matching each core point to a distinct assigned
  vertex along a bare edge.

Every independent $C$-set on a side must therefore take **full** shores.
For a proper pattern it must include every vertex assigned to $a$ in
$Z_P$, since $a$ itself is absent. Indeed, choose one such vertex for
the matching and all the others are unmatched and needed as well.
For the full pattern it must include all the $E_t$.

## 4. The unrestricted obstruction

Fix either side $H$ of any one good signing and **any** independent
$A\subseteq F$. Construct a disjoint independent $C$-set. At a switch
met by $A$ choose the opposite shore. At an untouched switch choose
shore 1 exactly when $A$ misses $G_t$. With the resulting pattern $P$,
$$
 A\cap D(P)=\varnothing,\qquad
 A\cap G_t=\varnothing\quad(t\in P).
$$
For the second relation a touched switch choosing 1 has $A$ on shore
0, which excludes the whole group.

**Full pattern.** In $M$ there is an opposite edge $xy$ missed by $A$.
Otherwise $A\cap M$ is an independent cover of the opposite edges and
would give a good colouring through $a$. Take
$$
 D(T)\ \cup\ \bigcup_{t\in T}E_t\ \cup\ L(axy)\ \cup\ \{x,y\}.       \tag{3}
$$
All parts are disjoint from $A$. The only host edge in this set is
$xy$, absent from $H$. Its size is $C$. This witness never uses $p_a$.

**Proper pattern.** Take $D(P)$, all $E_t$ for $t\in P$, a maximum
independent set of $T[P]$ and all of $Z_P$. This has size $C$ by (2)
and is independent since $t_P\notin P$ and there is no core point.
Only $Z_P$ could meet $A$.

1. If any switch is touched, every member of $Z_P$ sees a point of
   $A$ on its unchosen shore. So there is no intersection.
2. Otherwise $A$ meets $G_{t_P}$. An intersection with $Z_P$ requires
   $t_P=p_v$ and $A\cap G_{t_P}=\{p_v\}$, by the single omitted
   incidence. If $v\ne a$, the only possible intersection is the unique
   vertex assigned to $v$. Replace it by $v$ if necessary. Its bare
   edge to $v$ excludes $v$ from $A$. The only marker seeing $v$ is
   missing from $P$, there is no further vertex assigned to $v$ in
   $Z_P$, and no other core point was used.
3. If $v=a$, the ordering forces $P=T\setminus\{p_a\}$. No switch
   was touched, all other groups miss $A$, and $A$ misses $E_{p_a}$.
   Use (3) instead. Its link edge exists by the same argument and
   the unused $p_a$ is precisely what permits this change of pattern.

This proves (1). Taking $A=\varnothing$ also proves exactness of the
ambient cap. No case asks whether $A$ retains any spoke, avoids any
old label, or comes from an assignment. In particular (1) rules out
all joint independent replacements even after dropping the entire row.

## 5. The actual paid step

Every minimal noncolourable marked witness lies in $D$ and uses $a$,
because the only marked edges are in $D$ and $D-a$ is colourable.
Such a witness exists by finiteness. Hence $a$ is live, and no auxiliary
vertex, even one of enormous bare degree, is live.

For a live vertex write $d_m$ for marked degree into the live set and
$d_b$ for bare degree into the current remainder. The initial payment
is $2d_m+4d_b$. Minimising the adaptive score maximises $3d_m+2d_b$.
These follow from [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean)
and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean).
At the initial step $d_m\le q-1$ and for every other core point $v$,
$$
 d_b(v)=1+(2^m-1),\qquad
 d_b(a)-d_b(v)=\sum_{P\subsetneq T}(z_P-q)>\tfrac32(q-1).
$$
Here the 1 is the marker, and (2) gives the strict inequality. Thus $a$
strictly wins both comparisons. Deleting it makes the marked remainder
colourable, so the very first minimum-shortfall trial succeeds. This is
the first branch of [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
`StopRule`, with zero nonterminal steps and debt one. For any admissible
witness order and excess floors, the starting size and energy conditions
follow from a live witness by `trace_floor` there. No later adaptive trial
or tie choice is needed.

The conclusion holds for every signing after this deletion and every
execution of that selection rule. We make no claim for a walk allowed
to choose a different live point arbitrarily. Both old graphs are
connected already using bare edges. Any pattern vertex connects the
switches, each group meets its switch and every remaining core point has
a marker. The $k_t$ may be increased independently, giving every
sufficiently large $C$, with $N-2C=s-1-2c$ fixed and $N/C\to2$.
This is consistent with the small-order bound in
[Blocker §2](../../Traces/Blocker.md).

## 6. Private maxima, releases and prices

**Which maxima avoid $B$?** In this family they must use $D(T)$.
They take all extra points, exactly one of each surviving core–marker
pair, and the tree bonus. Indeed $a,p_a$ are both absent. Every leaf
taken must index a triangle through $a$, since selecting a leaf for
any other triangle forces all three of its vertices, impossible on a
good side. Thus each selected leaf certifies an opposite link edge
in the maximum. Conversely (3) realises each such edge with no other
link point.

In fact all switch points and all group points except $p_a$ have a
bare neighbour in $B$. For a group take $P=T\setminus\{t\}$, and
for a switch take proper patterns with the two values at that coordinate.
Each of these adjacencies can be witnessed in $Z_P$ by **every** vertex
assigned to $a$ there. Thus after releasing fewer than
$\min_{P\subsetneq T}(z_P-q+1)$ bare neighbours, every compatible row
still avoids all these points. This bound can be made arbitrarily
large with $b$. The point $p_a$ itself never enters (3).

Fix any removable $H$ clause $xy$ and any permitted $U$ as in §1.

* On $\bar H$, neither $x$ nor $y$ can be added to $\bar W$. Otherwise
  that row on the link would be independent and cover all $H$ edges,
  solving the formula. The maximum (3) for $xy$ therefore misses
  **every** independent enlargement of $\bar W$.
* On $H$, keep $R=W\setminus\{h\}$ for either endpoint. The other
  endpoint blocks $h$. Among the opposite edges missed by
  $U\setminus\{h\}$, all have the form $hz$. Some such $z$ has an
  $H$-neighbour in $R$. Otherwise add all these $z$ to the reduced
  link row. They are pairwise nonadjacent since the link is
  triangle-free, and this would solve the formula. The maximum (3)
  for this $hz$ is private to $h$ in $W$ and lies entirely in
  $N_H(R)$. Even an unrestricted augmentation keeping $R$ misses it.

These same fixed witnesses survive the bounded bare releases just
described since their two link points were blocked by link contacts.
If arbitrary marked contacts are released too, the missed opposite edge
can change with the row. While the bare bound holds, (3) still suffices
by inconsistency. Beyond it §4 handles even simultaneous unrestricted
releases on either side.

**Erasing the original clause.** Every removable edge $xy$ has an
opposite common neighbour in $D-a$. Otherwise moving $xy$ to the other
sign creates no triangle there and the assignment satisfying all the
other clauses gives a good colouring of $D$. For each such centre $z$,
use $D(T)$, all $E_t$ and $L(xyz)\cup\{x,y,z\}$. This has size $C+1$
and sole $H$ edge $xy$. Thus the original one-edge erasure fails even
before restoring $a$. Together with (3) these give both witnesses of
Joint §3 for every removable clause.

**Arbitrary subgraphs of the host.** A triangle-free spanning subgraph
colours the core edges by membership. By noncolourability some core
triangle $Q$ is missed entirely. Now $D(T)$, all $E_t$ and
$L(Q)\cup Q$ form an independent $(C+1)$-set in the output. This
lower bound allows arbitrary erasures and additions within host pairs.

**One old addition suffices.** Choose $f\in E_t$ and $g\in E_u$ for
distinct coordinates. Add $fg$ and restore $a$ adjacent just to $B$.
The old neighbourhoods of $f,g$ are disjoint. They see different
switches and no pattern vertex sees extras at two coordinates. Neither
belongs to $B$, which is independent. Thus there is no triangle.
Without $a$ the cap only improves. An old $C$-set missing $B$ would
have used all extras, now impossible. This verifies the edited cap
without transporting safety to the output. The same edit and row
work simultaneously on both signs.

**One old deletion also suffices.** Erase a single switch edge $uv$,
restore $a$ adjacent only to $u,v$. This is triangle-free. Any newly
independent old set takes both ends, hence at most two points in this
switch and at most $k-k_t+2+s<C$ in all. Sets using $a$ avoid both
ends, so the erasure is irrelevant to their old part. Every original
$C$-set took a full shore and met $\{u,v\}$. This proves the cap.
Two contacts are optimal under old erasures only, since an empty or
singleton row is already independent on the unchanged side and its
miss persists. Together with (1), both old-edit minima are exactly one.

## 7. Relation to earlier examples

In 19 §§6–7 the single extra contact $f$ with $B$ already works on
the unchanged side. The guard paths there forbid particular old
additions when the row stays inside the original neighbourhood. They
do not obstruct $B\cup\{f\}$. In [Hitting](../../Traces/Hitting.md)
the guards charge each specified chord to lost bare spokes. Releasing
those spokes for an entire hitting set gives an independent row at
unchanged old edges by the upper bound there. Arbitrary costs in that
model therefore do not give (1). Here the extra points common to the
full-pattern witnesses are themselves blocked by bare spokes, and a
separate maximum answers rows that abandon those spokes. No protected
incidences are assumed in §4.

The construction settles the unchanged-side question. The [follow-up](Two.md)
refutes universal sufficiency of one old pair change. The unrestricted
comparison in full generality remains open. There is no
alternating boundary, outside saturation or criticality hypothesis in
the proof, and no inference about a longer walk.

## 8. Controls and provenance

**Paper versus computation.** The existence proof uses the sender
construction in Forced §1. No negative conclusion about the live host
depends on a finite search, computed rank table or solver. The terms
$\alpha(T[P])$ in (2) can for example be defined by enumerating all
subsets of $P$. There is no new Lean compilation or formalisation here.

Run from the repository root with standard-library Python (tested on
3.12.16). The checker reads the stored certificate without importing
the producer. To reproduce both outputs use

```bash
set -eu
d=RamseyRelative/Parallel/31-exchange
tmp=$(mktemp -d)
python3 -B "$d/check.py" > "$tmp/check"
diff -u "$d/Checks.txt" "$tmp/check"
python3 -B "$d/produce.py" > "$tmp/witness"
cmp "$d/Witnesses.json" "$tmp/witness"
```

* [Witnesses.json](Witnesses.json) gives one failed clause for each of
  the 512 spoke masks, one mask surviving each single removal, and the
  local independent sets for the proper patterns of the small control.
  Bit $j$ records the sign of spoke $j$. Clause indices start at zero
  and follow the two cycles in order. [check.py](check.py) also tests
  all five passing masks per removal, both endpoint blockages and the
  opposite blockage, then all 135 independent link rows per side and
  the 1,024 subsets of leaves for a binary tree on ten leaves.
* A separate control uses the single triangle $axy$, $b=12$, with
  coordinates $p_x,p_y,y_{axy},p_a$. Its four switches give 16 patterns.
  It checks the actual adjacencies on independent twin classes, maximal
  weights by direct enumeration, the chord test, the mixed-switch
  bound and the local row cases including the exchange and fallback.
  Taking a nonempty class in a maximum takes the whole class, so weights
  count all its labels. A proposed row touching a class forbids that
  class in a disjoint full-class witness. In the untouched-switch test
  only the first missing group, the pattern vertices and core endpoints
  need probing. The full-pattern and fallback tests assume an available
  opposite edge, tested separately on the two pentagons. The triangle
  is colourable. Neither control instantiates the live sender core.
* [Checks.txt](Checks.txt) records all outputs, including the two
  old maximum counts, 52 with $xy$ absent and 43 with it present.
  [produce.py](produce.py) regenerates the certificate.

**Base.** Refreshed `research/rr-24-synthesis` at
[11e151991283a453d6fa95bc38288f297f328b7a](https://github.com/Drefetr/open-math-agents/commit/11e151991283a453d6fa95bc38288f297f328b7a),
identical to the reference. The target branch was absent.
Used a separate sparse checkout reconstructed through the GitHub
connector after Git transport failed. The earlier reports were read
separately at the [ledger](../24-synthesis/Sources.json) pins
[18 §§2–3](https://github.com/Drefetr/open-math-agents/blob/b2ed23ecf1c17f363a1ac2102491b85476630755/RamseyRelative/Parallel/18-blocked/README.md)
and [19 §§1–7](https://github.com/Drefetr/open-math-agents/blob/2564b22e1ba4a211bc38826645fd543697115336/RamseyRelative/Parallel/19-spoke/README.md).
The whole-side test here concerns the old labels before any boundary
rewrite, as distinguished in [Debt §1](../24-synthesis/Debt.md).
