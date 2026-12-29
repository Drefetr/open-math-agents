# 41 · Three deletions can cost exactly four old pairs

**No.** There are finite noncolourable K₄-free hosts of arbitrarily large
exact safe cap $C$ for which every adaptive route deletes the same three
independent roots and stops. For **every** good signing of the remainder
and **each** of its two sides the following hold.

* The full formula at each root is the two pentagons of 31, with signs
  $01010$ and $10101$ up to inversion. Each of the ten clauses is removable.
* The side gains two with no changes. The two new vertices can be adjacent.
* With at most **three** old unordered pairs toggled, the maximum gain is
  still two. This includes arbitrary insertions, erasures and mixtures,
  with all new rows and all new edges chosen afresh on the final graph.
* Four bare erasures suffice for gain three, keeping a displayed unedited
  pair and all its incidences. The pair, erasures and third row can be
  fixed simultaneously for all these signings and signs.

This refutes the proposed two-pair theorem even in the narrower link
pattern. It gives no counterexample to the unrestricted Ramsey-relative
bridge. In particular the four-erasure construction pays the entire debt
here. The proof is on paper with a small exhaustively certified lemma on
13 indices. There is no new kernel-checked result.

[Extension tests](Tests.md) proves the fixed-pair reduction, the joint
erasure tests, a mixed test and several consequences for **every** winning
pair in a failure. It checks both requested earlier families, including
their spare rows. The counterexample below arose from asking how to
prevent the cross erasures in [36, Walk §5](../36-synthesis/Walk.md).
Instead of two classes with diagonal exceptions we use thirteen classes.
An old maximum and a set one below maximum have different possible class
supports. Two rows must miss a **common** set of the second kind.

## 1. Finite lemma

Let $J$ on $\mathbb Z/13$ have differences $\pm1,\pm5$, and put
$S=N_J(0)=\{1,5,8,12\}$. Write $E(X)=E(J[X])$, $e(X)=|E(X)|$.
The graph is triangle-free and has diameter two (add the differences).
It has independence four. Its independent four-sets are called supports.
Let $\mathcal A$ be those avoiding 0, $\mathcal B$ those containing 0,
and $\mathcal P$ the members of $\mathcal A$ meeting $S$ exactly once.
Every member of $\mathcal A$ meets $S$ by maximality. There are
$27,12,12$ members respectively.

1. Some member of $\mathcal P$ avoids any two specified indices.
2. Call $X$ eligible if $e(X)\le3$ and it hits $\mathcal A$.
   Then $|X\setminus S|\le e(X)$. For any two eligible $X,X'$ with
   $|E(X)\cup E(X')|\le3$, some member of $\mathcal B$ misses $X\cup X'$.
   This includes $X=X'$.
3. For $|B|\le3$ let $L(B)$ consist of the $i\in S$ such that
   **every** $t\in\mathcal P$ with $i\in t$ meets $B$. Then
   $|L(B)|\le |B|$ except for
   $$
     \{2,6,7\},\quad\{3,4,9\},\quad\{4,9,10\},\quad\{6,7,11\}.
   $$
   For each exception $L(B)=S$, and every eligible $X$ with
   $X\setminus S\subseteq B$ and $|X\setminus S|=e(X)$ has $e(X)\le1$.
4. The set $P_*=\{0,1,2,6,9\}$ hits **all** supports and induces just
   the four edges at 1.

**Finite proof.** [Projection.json](Projection.json) records the complete
support list, all eligible masks, a disjoint member of $\mathcal A$ for
each other mask of cost at most three, a common missed member of
$\mathcal B$ for every required unordered pair and the entire loss table.
Bit $j$ is index $j$. [verify.py](verify.py) builds both cycles directly,
scans all 8,192 subsets, recomputes the domains and checks the witnesses,
including all ordered pairs and all 378 small $B$. It checks the size
inequalities, the exceptions and the star directly. There are 1,951
cheap masks, 79 eligible and 407 compatible unordered pairs including
repetition. The checker does not import [produce.py](produce.py).
See §8 for replay. This is the only finite search input to the proof.

## 2. Shared cores and four private layers

We use [31, README §§2–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md)
(the original complete bipartite switches) with two changes. We give the
details needed for the interface here.

Make three disjoint, equally sized cores, each with its own root $a$.
Start each with the cone over the cycles $(0,1,2,3,4)$ and $(0,5,6,7,8)$
in local coordinates. Use **three** private copies of the forcing part
of 31 §2, identifying only the cone. Each has a fresh reference edge and
separate distant equality or inequality senders to all ten cycle edges
as in [Forced §1](../../DegreeThree/Forced.md). Prescribe the cyclic words
$01010,10101$ relative to the reference. No sender attaches to the root.
Signal separation prevents new chords or mixed triangles. Delete edges
of the forcing devices in no triangle. Each single copy is K₄-free and
colourable off its root. The three colourings can agree on the full link
by inversion. A clique using private vertices stays in one copy.

A spoke at the shared cycle point with sign 0 forces alternating signs
round the first cycle and fails at closure. Sign 1 fails on the second.
Removing any clause leaves an intact odd cycle with a tree attached.
Alternate spokes on the intact cycle except for equal signs opposite
the closing edge there, and properly two-colour the tree from its
attachment. Thus all ten removals work. The whole core is noncolourable.
In **each** copy, every link edge has a common neighbour off the root
on the opposite sign, in every good signing off the root. Otherwise flip
the edge and use a solution deleting its clause. Its ends necessarily
had the old edge sign on their spokes, so this would colour that copy.
The centres are private since the link is triangle-free. We get three
distinct centres.

Let $Q$ be the union of the three cores, $D$ the three roots, and
$M=Q\setminus D$. For each $i\in S$, build the private construction of
31 §§2–3 once on **each** core, sharing all of $Q$ between the four
layers. Write $Y_i$ for the union of the private points at $i$. The
layers are pairwise anticomplete. Use the same parameters throughout.
All edges outside $Q$ so far are bare. The sum of the three individual
caps in one layer is $k$. We use the following facts.

* The safe cap of $Q\cup Y_i$ is at most $k$. Each $y\in Y_i$ belongs
  to a host-independent $k$-set $T_i(y)\subset Y_i$ containing a
  neighbour of **every** vertex of $Q$. There is also such a default
  $T_i^*$.
* On either terminal side, for an independent row on $M\cup Y_i$
  there is a disjoint independent $k$-set there. This remains true
  if the edges within $M$ change arbitrarily except that the link
  edges on the side are unchanged, opposite link edges remain absent
  and no edges are added between cores.
* For a present link edge $xy$ and any of its opposite centres $z$,
  there is a $(k+1)$-set on $Y_i\cup\{x,y,z\}$ using those three
  points whose only side edge is $xy$.

Here and below core vertices are counted as labels, so a set on $Y_i$
alone never uses a root. To verify the facts, recall the selector of
31. Within one core of order $q$ with $\ell$ triangles use a marker
$p_v$ at each vertex, one leaf per triangle joined to its markers,
and a binary tree on the leaves. Each internal node contributes an
edge, one end seeing all leaves in each respective child subtree.
Call the private selector $T$, with $p_a$ last. If $j>0$ leaves occur,
$j-1$ internal edges are unavailable and one core-marker pair must be
empty by safety. This gives the cap $q+\ell-1$ on core plus selector,
also valid with no leaves. A selected triangle leaf, a compatible
point per internal edge and all markers outside the triangle give
$\ell+q-3$ points compatible with its three vertices.

For clarity, the remaining parameters are those of 31. For $n=|T|$
take $b\ge n+2q+2$, $c=bn+q+\ell-1$, groups $G_t$ consisting of $t$
and $b$ independent extras, and for each proper pattern $P\subsetneq T$
an independent set $Z_P$ of size
$c-b|P|-\alpha(T[P])$. Assign one vertex to each core vertex and all
surplus to $a$. Each sees its assigned vertex $v$ and the group at the
first omitted coordinate, except for the marker $p_v$ if there.
At each coordinate put a balanced complete bipartite switch of shore
size exceeding the entire nonswitch order of this copy plus two.
$G_t$ sees shore 0 there. $Z_P$ sees the shore opposite the pattern
bit at every coordinate. There are no other edges. The marker exception
and the opposite shore at the first omission keep the new edges bare.

Each switch contributes at most one shore. An empty switch already
gives strict slack. Otherwise the used shores specify $P$. For $P=T$
the nonswitch bound is $c$ by the selector. Otherwise the groups
contribute at most $b|P|+\alpha(T[P])$, and the core together with
$Z_P$ contributes at most $|Z_P|$ by the assigned matching. Thus each
individual cap is $c$ plus the sum of the shore sizes. For private
equality take full prescribed shores. In the full pattern take all
extras, all markers and one member of each internal edge. In a proper
pattern take all available extras, a maximum of $T[P]$ and all of
$Z_P$. These choices cover the private vertices (use singleton
patterns for selector vertices and the empty pattern for shore 0).
Both choices neighbour every core vertex by markers or assignments.
Take products over cores. For the third fact, in the affected core
use the full pattern with all extras and the triangle-leaf choice
above for $xyz$ together with $x,y,z$. Use private defaults elsewhere.

For the disjoint response, in each component choose opposite to a
touched shore, and at untouched switches choose bit 1 exactly when
the row misses the group. Thus the selected shores and groups miss
the row. For the full pattern there is an opposite link edge $xy$
outside the row, since an independent cover of all opposite link
edges would solve the spoke formula. Use the leaf choice for $axy$
with $x,y$ alone and all extras. For a proper pattern the only
possible conflict in the private equality set is in $Z_P$. If any
switch was touched, it excludes every such conflict. Otherwise the
first omitted group was hit, so conflict requires a hit just at
$p_v$ in that group and an assigned vertex for $v$ in the row.
For $v\ne a$ exchange that unique vertex for $v$, absent from the
row by its incidence and compatible because its marker is omitted.
For $v=a$ only the last coordinate was omitted. Return to the full
pattern response, which avoids $p_a$ and uses no hit extras. The
only same-core pair used is an opposite link edge. Combining the
three responses uses the absence of cross-core edges. This proves
the second fact even under the indicated core changes.

## 3. Classes, cap and route

Put an independent set $W$ alongside the layers. Include three private
markers per vertex of $Q$ seeing that vertex. Also include three guards
for **every** pair of vertices in different cores, each seeing the pair.
This includes roots. Write $w=|W|$. These are all contacts of $W$ until
the classes below. This extra guarding matters because a product of
responses in §2 can use points in several cores.

Let $h=|Q|+w+\sum_i|Y_i|$. Take a sufficiently large integer $m$, and
form independent classes $U_j$ indexed by $J$ with sizes
$$
 |U_0|=m-w-1,\qquad |U_i|=m-k\quad(i\in S),\qquad
 |U_j|=m\quad(j\notin S\cup\{0\}).
$$
Join classes completely on the edges of $J$. All classes in $S$ see
all of $W$. For each $u\in U_j$ and each $i\in S\cap N_J(j)$ prescribe
one set $T_i(y)$ as its neighbours in $Y_i$. Give **every tuple** of
these choices to at least $h+10$ distinct points of $U_j$. Take
$m>h+10$ large enough for all the repetitions including the empty
tuple and fill any unused slots by repeating a tuple. There are no
other edges. These rules define a finite graph. Use
$$
 C=4m,\qquad F=V(G)\setminus D,\qquad N=13m-w-1-4k+h-3.
$$

All the new edges are bare. In particular two adjacent classes cannot
both contact a given layer, since their indices would form a triangle
with its index. The same holds for $W$ with index 0. Each prescribed
set is host-independent, and $W$ has no adjacent pair of core
neighbours at any one vertex. Thus the entire graph is K₄-free,
and its marked graph has edges only in the three cores. In particular
the additional root neighbours are bare. **The full marked links**
are unchanged. This particular family has disjoint links. We make no
disjointness assumption on instances of the question.

An ambient-safe selection of size at least $4m-2$ must use exactly
four classes with independent support $t$ in $J$, since $3m+h<4m-2$.
It omits at most $h+2$ points of any represented class. If $i\in S$
is outside $t$, maximality gives a neighbour of $i$ in $t$. Tuple
repetition then excludes every point of $Y_i$. Let $b_t$ be the total
number omitted in the represented classes.

* If $0\in t$, all $Y_i$ are excluded. The matching between $Q$ and
  its private markers bounds $W\cup Q$ by $w$. The total is at most
  $4m-1-b_t$.
* If $0\notin t$, then $I=t\cap S$ is nonempty, $W$ is excluded and
  the $|I|$ bounds on $Y_i\cup Q$ give at most $|I|k$ even counting
  the core several times. The total is at most $4m-b_t$.

All classes on $t\in\mathcal A$ together with the private defaults of
the represented layers give a host-independent $C$-set, proving
exactness. The same bounds hold for each terminal side since its
independent sets are ambient-safe under the frozen marking. In
particular **every top** (independent $C$-set) uses all points of the
represented classes and avoids index 0. Choose two disjoint rows each
having one vertex in each $U_i$, $i\in S$, and join their new vertices
$p,q$. The rows are independent and both hit every top. This proves
the pair premise on every side.

For liveness use [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
and the score calculation in 31 §5. Each surviving root is live by
minimising a witness in its intact core. Only core vertices can be
live and a core without its root is colourable. For marked degree
$M'$ into the live set and bare degree $B'$ into the remainder, the
first trial maximises $2M'+4B'$ and the adaptive choice maximises
$3M'+2B'$. For core order $q$, $M'\le q-1$. Every core point gets
the same bare increment from $W$ and none from the classes. The
private contribution for a root exceeds that for any nonroot by
$4\sum_{P\subsetneq T}(|Z_P|-q)>\tfrac32(q-1)$.
All these bare contacts remain. Thus both choices are roots. With
two or more roots the first trial fails and consumes no deletion,
and the adaptive deletion leaves another intact core. At the last
root the first trial succeeds. The live witness supplies the size
and energy floors as in the trace proof. The host is noncolourable,
the three actual deletions are exactly $D$ in some order, and the
remainder admits a good signing.

## 4. What survives three edits

Fix **any** terminal signing and either side $H$. Let $K$ be the
old graph in a proposed extension, with at most three old pairs
toggled. Necessarily $K$ is triangle-free with $\alpha(K)\le C$.
We use only these final conditions. Any nonedge with three distinct
common neighbours in $H$ cannot be inserted, since each corresponding
two-edge path would need a separate erasure. This protects the
following pairs whenever used together.

* Two points in the same class or in nonadjacent classes, by diameter
  two and class sizes.
* $U_j$ with $Y_i$ for $j=i$ or $ji$ a nonedge, by a common adjacent
  class and the repeated prescriptions through each private point.
  Likewise $Y_i$ with $Y_{i'}$ for distinct indices using $U_0$ and
  the simultaneous tuples.
* $W$ internally and with any class on a support through 0, using
  common neighbours in classes in $S$. In the latter case use that
  every index different from 0 and nonadjacent to 0 has a neighbour
  in $S$.
* Two points of $M$ in different cores, by the three guards. An
  opposite link edge is protected by its three centres on this side.
  A pair from $U_s$, $s\in S$, to $M$ is protected by the three
  private markers.

**No present link edge $xy$ can be erased.** After that erasure there
are at most two insertions. Choose a single-layer support
$t\in\mathcal P$ avoiding any class indices spoiled by an insertion
from a class to $M$, and any layer indices spoiled by an insertion
within $Y_i$ or from $Y_i$ to $M$. Each such insertion forbids at most
one index, so §1 applies. With $i$ the unique point of $t\cap S$,
use all the classes of $t$ and the $(k+1)$-set from §2 in layer $i$.
Of the three possible centres choose one for which neither leg to
$x,y$ was inserted. No other pair of core vertices is used. By the
protections and choices this gives an independent $(C+1)$-set in $K$.
This proves the claim. In particular the within-core changes allowed
in the response of §2 cover all the remaining cases.

## 5. Every row and every pair of rows

Take **any** independent row $A$ in $K$ hitting every independent
$C$-set of $K$. Such rows are necessary for each new vertex, whether
or not an unedited pair is retained. Put $R=\{j:A\cap U_j\ne\varnothing\}$.
Enlarge this index set to $X$ by including each $i\in S\setminus R$
for which the following holds.

> For every $j\in R\cap N_J(i)$, at least one edge from $U_j$ to
> $Y_i$ has been erased.

An empty list qualifies. Each edge of $E(X)$ costs a distinct old
erasure. Inside $R$ this is a class-to-class edge by row independence.
An added index can only meet an original index, and costs the
corresponding class-to-layer erasure. Since $S$ is independent, the
same count works for the **union** of these edge sets over several
rows. A given old erasure accounts for only one index pair.

**$X$ is eligible.** If $t\in\mathcal A$ misses $X$, take all its
classes. For each $i\in t\cap S$ there is $j\in R\cap N_J(i)$ with
all $U_j$ to $Y_i$ incidences intact against erasure. Pick
$u\in A\cap U_j$. Its prescribed $k$-set in $Y_i$ misses $A$ and
is still independent in $K$ because the edges to $u$ survive and
$K$ is triangle-free. Use one such set per represented layer.
The protections in §4 make this union independent together with the
classes, giving a missed $C$-set. This contradiction proves eligibility.

**$A$ misses $W$.** The extra argument here uses the single-layer
supports to distinguish genuine class contacts from added indices.
Write

* $D_1\subseteq S$ for indices with a toggle within $Y_i$ or between
  $Y_i$ and $M$,
* $Z$ for indices with an insertion between $U_j$ and $M$,
* $B=(X\setminus S)\cup D_1\cup Z$.

The two edit counts are separate from the erasures charged to $E(X)$.
If $A$ meets $W$, all its $S$-class contacts must also have lost
edges to $W$, giving the additional charge $|R\cap S|$. Thus
$$
 |B|\le |X\setminus S|+|D_1|+|Z|
 \le e(X)+|D_1|+|Z|\le 3-|R\cap S|.                    \tag{1}
$$
For each $i\in S\setminus R$ we must have $i\in L(B)$. Otherwise
take a single-layer $t$ at $i$ avoiding $B$. It misses $R$, and
$Y_i$ and its core contacts are intact. Apply §2 to the restriction
of $A$ to $Y_i\cup M$. Its disjoint response joins every class of
$t$ by §4 and the exclusion of $Z$. This again gives a missed
$C$-set. Therefore $|L(B)|\ge4-|R\cap S|>|B|$.

Only the four exceptions of §1 remain. Each forces equality throughout
(1), $D_1=\varnothing$ since $B$ avoids $S$, and
$|X\setminus S|=e(X)\le1$. Thus $|Z|\ge2$.
Every $U_j$ to $M$ insertion needs an erasure. Indeed $j\notin S$
by §4, so some $i\in S$ neighbours $j$ by diameter two (also for
$j=0$). The prescribed set of that very class point in $Y_i$
contains a neighbour of the proposed core endpoint by §2.
The layer-to-core edge is intact since $D_1$ is empty. Hence a
$U_j$ to $Y_i$ erasure is required **at this class index**. Two
different indices in $Z$ would require two separate erasures in
addition to two insertions. This contradiction excludes $W$.

**Joint obstruction.** For any two candidate rows on this same $K$,
the union cost in §1 is at most three. Choose the common missed
$t\in\mathcal B$. Its classes and **all** of $W$ remain independent
by §4, have size $C-1$ and miss both rows. The new vertices must
be adjacent. This holds even for repeated rows. Three new vertices
would therefore require a triangle. It also explains the obstruction
for every unedited pair. All winning pairs are adjacent, and every
two candidate rows miss a common near, even after the allowed edits.
No optimisation over the choice of pair, sign or new graph bypasses
this argument.

## 6. Matching upper bound

Keep $p,q$ of §3 including their edge. Choose one fresh representative
in each class indexed by $P_*$, distinct from their row contacts.
Erase the four edges among these five points. They are precisely a
star with centre in $U_1$, and are bare. Add $r$ with these five
neighbours and no new edges to $p,q$. This is triangle-free.

Take an independent selection in the result. If its old part contains
both endpoints of any erasure, remove the five representatives from
consideration. The remaining occupied class indices form an independent
set in $J$ avoiding 1 and all its neighbours. Indeed the selected leaf
excludes the rest of $U_1$, and the selected centre excludes the
remaining points of all its neighbouring classes. There are at most
three such indices by adjoining 1. Thus the selection has size at most
$3m+h+5+2<C$.

Otherwise the old part was independent on the original side. We need
only consider old parts of size at least $C-2$, since at most two
new vertices can occur. Apply the two counts in §3. For $t\in\mathcal A$
each selected new vertex costs a different omitted point because its
row meets the represented classes and the rows are disjoint. For
$t\in\mathcal B$ the one unit of slack pays for at most one of $p,q$,
and $r$ again costs an omitted point. This proves the cap, including
all nonextendible traces. In particular the erasure criterion in
[Tests §1](Tests.md) works with four forced erasures in the displayed
pair extension.

## 7. Scope and hand-off

For synthesis, replace the proposed universal two-pair implication by
the exact price **four on this family**, valid for each sign of every
terminal signing on every adaptive route. The lower bound uses no
intermediate cap, no prescribed identities and no separation of edits
by trace. The displayed adjacent pair is already optimal for the
minimum edit count. A nonadjacent winning pair is excluded here by
the common near. Thus the first remaining restricted implication is
whether two changes suffice when **every** winning pair must be
nonadjacent on a side with gain two. More generally, does any fixed
edit budget suffice at debt three under the full ten-clause and pair
hypotheses? Neither the example nor the local tests establish a
universal upper bound. The unrestricted bridge remains a separate
problem.

The private-layer interface, class-support argument and price proof
are paper results. The finite lemma is verified by exhaustive
standard-library code. Sender existence is used as proved in
[Forced §1](../../DegreeThree/Forced.md). No large host is generated,
and the Python checks are not Lean proofs. There is no numerical
endpoint conclusion or change to verified imports.

## 8. Reproduction and sources

The refreshed source branch `research/rr-36-synthesis` was
[382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b](https://github.com/Drefetr/open-math-agents/commit/382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b),
identical to the reference. The destination branch was absent.
Git transport failed certificate verification. I used the GitHub
connector and an isolated sparse checkout with the commit and
relevant trees reconstructed and hash-checked. The 31 report is pinned
in §2. The other historical input is
[32 at 8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088](https://github.com/Drefetr/open-math-agents/tree/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple).
Both were read in a separate temporary overlay.

Run from the repository root with Bash, coreutils and standard-library
Python (tested on 3.12.16). The only input to the checker is the
included certificate. The other scripts have no input. Each process
gets a 30 second wall and CPU limit and 256 MiB address space. Any
incomplete check is unknown.

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
d=RamseyRelative/Parallel/41-third
tmp=$(mktemp -d)
(
  ulimit -v 262144 -t 30
  timeout 30 python3 -B "$d/verify.py" "$d/Projection.json"
  timeout 30 python3 -B "$d/controls.py"
) > "$tmp/check"
diff -u "$d/Checks.txt" "$tmp/check"
(
  ulimit -v 262144 -t 30
  timeout 30 python3 -B "$d/produce.py"
) > "$tmp/proof"
cmp "$d/Projection.json" "$tmp/proof"
```

[Checks.txt](Checks.txt) gives the output. The local controls compared
the erasure tests with direct rank on 179,568 permitted rows of 5,617
labelled six-point pair graphs at cap four, checked both joint examples
and the mixed repair, all 32 choices of the Walk rows and free labels
in the switch-loss calculation, and the three ranks of the 21-point
block of 32. These controls are separate from the projection proof.
