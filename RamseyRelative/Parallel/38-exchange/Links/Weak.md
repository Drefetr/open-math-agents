# Weak edges at marked degree six

**The general exclusion is open.** This follow-up gives an order-sensitive
exclusion, a descent on crossing edges and restrictions on the coupled
private witnesses. All results are paper proofs.

Take a finite simple $K_4$-free graph $G$ of order $n$ and safe cap at
most $C$ with the **fewest marked edges** among all such graphs at
fixed $n,C$. An edge in no triangle is bare, one in exactly one triangle
is weak, and one in at least two triangles is thick. Marked means weak
or thick. A safe set contains neither a bare edge nor a triangle. Write
$m(i),b(i),B_i$ for marked degree, bare degree and bare neighbourhood.
All new graphs use their intrinsic marks, including after edge erasures.
No signed walk is used.

For the order results assume also that this is a first failure. Thus
$n=M_3(C)+1$, and at every smaller cap $j$ each capped $K_4$-free graph
has order at most $M_3(j)$. Write $\Delta=M_3(C)-M_3(C-1)$.

## 1. Statements and labels

Fix a weak edge $uv$ with sole triangle $uvw$. Each of its three
vertices has marked degree at least six by [Links §4](README.md).
Suppose one of them, $s$, has marked degree exactly six. On its six
marked neighbours use the labels $0,1,2,3,4,5$ of this table. Consecutive
digits denote an unordered edge.

| Position of $s$ | Weak edge | Other vertices of the weak triangle | Full marked link of $s$ |
|---|---|---|---|
| Endpoint | $s5$ | $0,5$ | $01,12,23,34,40,05$ |
| Third vertex | $25$ | $2,5$ | $01,12,23,34,40,05,25$ |

In both cases the **thick** edges of this link are exactly
$D=\{01,12,23,34,40,05\}$. Write $I=1$ in the third-vertex case and
$I=0$ at an endpoint. Define $d_i=m(i)-I[i=2]$, where the subtraction
is one exactly for label 2 in the third-vertex case.

The following restrictions hold.

1. $b(s)\ge1$ and $\sum_{i=0}^5m(i)\ge42+2I$. The latter is a local
   bound with a version on every subset of the six neighbours (§2).
2. At first failure $b(s)\ge\Delta-3$. **If $b(s)=\Delta-3$**, then
   for each of the two pairs $12,34$,
   $$
     \min(d_i,d_j)\ge7,\qquad \max(d_i,d_j)\ge8.                 \tag{1}
   $$
   In particular the four marked degrees sum to at least $30+I$.
   With the other two positions the sum is at least $43+2I$.
   Thus in any case failing (1) the bare degree must be at least
   $\Delta-2$. Section 3 gives the two smaller-cap graphs that force
   this, including extra conditions at $(7,8)$.
3. If **both** endpoints of $uv$ have marked degree six, $uv$ lies
   on an induced four-cycle. More precisely, four specified crossing
   tests must all fail by an intrinsic cap increase (§4). At
   $m(w)=7$ the link at $w$ forces three of the four crossings.
   There must also be a fourth, using a point outside $N_G(w)$.
   At equality in the joint order bound in §4, all four path ends
   then have marked degree at least eight.
4. When $s=w$, two private witnesses yield three matching conditions
   on their differences (§5). Even when their differences are smallest
   possible they require a specified three-edge path of conflicts.

These assertions use marked degree, which counts weak spokes too.
[Report 37 §5](https://github.com/Drefetr/open-math-agents/blob/43a8d15d6ae446ed1e90314cde3b60411534abe5/RamseyRelative/Parallel/37-descent/README.md)
also treats the broader case of six *thick* neighbours with additional
weak spokes. The extra spokes are not allowed in the six-point table.

## 2. Removing a whole star for the signing argument

Use signs $+$ for an edge to become bare and $-$ for an edge to erase.
A partial assignment **splits** if every touched triangle has both
signs. In $G$ no nonempty such assignment exists. Erase all minus edges.
Every plus edge becomes bare, so every lost triangle is paid within
itself. No old bare edge was erased. This would preserve the cap with
fewer marks.

It is convenient to regard a surviving triangle system as a list of
columns (edge labels) with a triple for each triangle. Keep columns
even if they lose all triples. An isolated column can be signed by
itself and is therefore impossible in a system retaining the no-split
property. A bipartite component of a nonempty link is likewise impossible
by signing the corresponding spokes alternately.

Here are two ways of inheriting this property.

* Remove a column occurring just once and its triple. Any split assignment
  on the remainder extends by signing the removed column opposite any
  signed member of the triple, or leaving it unsigned if untouched.
* Remove all the spokes at a vertex with link an odd cycle or an odd
  cycle with a single leaf, and remove its incident triples. To extend,
  if a rim edge is signed, alternate the spokes along the path left by
  dropping that rim edge. Give the two equal end signs the sign opposite
  that rim edge. If no rim edge is signed, leave the rim spokes unsigned.
  At the leaf use a sign opposite the parent spoke if signed, otherwise
  opposite the leaf's link edge if signed, otherwise leave blank.

The second operation also works when a rim or leaf edge would otherwise
lose its last triangle. The resulting isolated column would contradict
inheritance. These operations transfer only the signing obstruction.
No cap or order minimality is assumed of the reduced systems.

For the endpoint shape use [Links §4](README.md), or remove $s5$ first.
The residual link at $s$ on the remaining five spokes must be a
pentagon. For the third-vertex shape remove $uv$ first. The residual
link at $s$ is triangle-free on six vertices and has no bipartite
component. It contains a pentagon and the last point has one or two
rim neighbours. Two would give a duplicated pentagon, maximal
triangle-free, which cannot accept the missing $uv$. With one, the
missing edge joins the leaf to a point at distance three, giving the
table. Now apply the star operation, in the endpoint case directly to
the full star. No opposite edge of $D$ can vanish. This proves the
thickness assertion, and shows that the remaining column graph is the
original marked graph minus $s$ and, only in the third-vertex case,
minus $25$.

The full link becomes bipartite on deleting 0 in either case.
[Links §3](README.md) gives $b(s)>0$ by taking the two disjoint
shores as rows when there are no bare neighbours.

**Degree counts.** In the remaining column graph every nonisolated
vertex has degree at least five because its link has an odd cycle.
For any subset $J$ of the six labels, the following holds:
$$
  \sum_{i\in J}\big(m(i)-1-I[i\in\{2,5\}]-5\big)
          \ \ge\ |E(D[J])|.                                   \tag{2}
$$
Here brackets after $I$ denote indicators, and $D[J]$ denotes the induced subgraph of the displayed six-edge
graph. The quantities on the left are the initial excesses over five.
While there is a vertex of $J$ at current degree five, delete its
pentagon star. Every surviving neighbour loses exactly one degree
and must still have at least five, since its new degree is positive
and its link cannot be bipartite. Each edge of $D[J]$ lost this way
charges one unit to the endpoint still present. A deleted point has
no excess left. Every final survivor has at least one unit, enough to
pay all remaining edges since every subgraph of $D$ has at most as
many edges as vertices. This proves (2) and the sum bound.

We will also use $m(0)\ge7$ in both cases. At an endpoint this is
[Links §4](README.md), since 0 is the third vertex opposite a
degree-six endpoint. For the other case remove $25$ and then $s5$
but keep $s$. The link at $s$ is now a pentagon. The opposite edge
$05$ survives, as does $0s$. Two adjacent five-spoke vertices cannot
occur in this system. Indeed on removing the mutual spoke each of
their pentagons becomes a path of length three. Sign the two families
alternately with opposite signs on corresponding common points, then
sign the mutual edge either way. This splits every touched triangle.
So if $m(0)\le6$, vertex 0 still has six spokes. Its link on them has
lost $s5$. To rule this out, continue peeling columns occurring just
once to termination. All five spokes at $s$ persist, as any first loss
would leave it with degree four. Thus 0 must retain all six spokes.
Its terminal link now has minimum degree two and is nonbipartite, hence
a duplicated pentagon. This maximal triangle-free graph could not
have lost $s5$. This proves the assertion. Finally $m(5)\ge6+I$ by
(2) on a singleton.

## 3. Using the first-failure order

Let $P$ consist of all points outside the closed neighbourhood of $s$.
For $J\subseteq\{0,\ldots,5\}$ let $H_J=G[P\cup J]$. The only possible
conflict on adding $s$ to an intrinsically safe set here is an edge
of $D[J]$. Indeed $H_J$ contains none of the $G$-bare neighbours of $s$,
and $25$ in the third-vertex case is now bare. Thus $H_{\{1,3,5\}}$ has cap at
most $C-1$. Its order $n-1-b(s)-3$ gives $b(s)\ge\Delta-3$ by induction.

More generally, put $\sigma=b(s)+3-\Delta\ge0$. For every $J$ with
$|J|\ge4+\sigma$ we have
$$
 |H_J|=M_3(C-1)+|J|-3-\sigma > M_3(C-1).
$$
Consequently no split assignment on the intrinsically marked edges of
$H_J$ can make all the still marked edges of $D[J]$ positive.
Otherwise erase the negatives. Every safe set of the edited graph
was safe in $H_J$ and contains no edge of $D[J]$, so can adjoin $s$
in $G$. This gives a $K_4$-free graph of cap $C-1$ too large for
induction. If no demanded edge is still marked, even the empty
assignment suffices for the contradiction.

Now take $\sigma=0$. The following two tests are simultaneous, each
in its own induced graph of order $M_3(C-1)+1$.

| $J$ | Only required edge | Lost original marked neighbours at its first end | At its second end |
|---|---|---|---|
| $\{1,2,4,5\}$ | $12$ | $s,0$ | $s,3$ and also 5 as a marked contact if $I=1$ |
| $\{1,3,4,5\}$ | $34$ | $s,2$ | $s,0$ |

In the first row with $I=1$, label 5 is still present but $25$ is now bare.
All the listed rim edges were thick in $G$. There may be further
losses. Thus the marked degree in $H_J$ of either end $i$ is at most
$d_i-2$.

Write $ij$ for the target. It must still be marked. Its component in
the marked link at $i$ (the component containing $j$) must have an
odd cycle. Otherwise sign its spokes alternately, $ij$ positive.
The same holds at $j$. In particular $d_i,d_j\ge7$. If both equal
seven, both links are pentagons. The two-path assignment of §2 works
with $ij$ positive, also impossible. This proves (1), including the
claimed sums using the bounds at 0 and 5.

There is extra rigidity at $(d_i,d_j)=(7,8)$. The first residual link
is a pentagon. The second with $i$ removed cannot be bipartite.
Otherwise sign it alternately and choose the orientation of the
first path so that the two common points each have at least one
negative spoke. This is possible since the path gives opposite signs
at its ends and the second colouring can be flipped to give at least
one negative. Use $ij$ positive. Hence the second link without $i$
is a pentagon on five points. Its additional vertex $i$ has exactly
two neighbours there, the two common points, so duplicates one rim
vertex.

A further way to apply the order test is to remove any split assignment
in $H_J$ by discarding its signed columns and touched triples. If a
single target is forced, it must persist through **every** such step,
since the first assignment signing that column could be flipped and
combined with the earlier assignments. Keep all unsigned columns,
even if isolated. At termination the surviving target lies in a
triangle component admitting no good signing. With several targets,
**at least one** must survive any sequence in which each discarded
assignment signs at most one target column, by flipping each separately.
This is a condition on the smaller-cap instance, which itself was
never assumed minimum-marked.

## 4. Paying the crossings with a third site

Here $uv$ is weak with sole triangle $uvw$. We first allow arbitrary
marked degrees. Put $H=G-\{u,v,w\}$. In the exclusive neighbourhood
$N_G(u)\setminus\{v,w\}$ take an independent row $A$ containing $B_u$
and meeting every edge of that neighbourhood still marked in $H$.
Take $B$ similarly at $v$. Both rows are in $H$ and disjoint by
weakness. Every intrinsic trace in $H$ missing $A$ allows $u$ to
return in $G$, and similarly for $B,v$. Missing both allows both,
since their only joint obstruction would use $w$.

**Test for every such choice.** Erase all crossings $F=E_H(A,B)$ and
recompute markings in $H'=H-F$. Necessarily
$$
                         S(H')\ge C+1.                         \tag{3}
$$
Otherwise install three sites with rows $A,B,A\cup B$ and the single
edge joining the first two. Their contacts are all bare since $A\cup B$
is now independent and $A,B$ are disjoint. An intrinsic $H'$-safe
trace missing either row $A$ or $B$ is safe in $H$. Indeed no erased
edge lies in that trace and an old bare pair cannot have become marked.
It admits the corresponding return, hence has size at most $C-1$.
Missing the union costs two by the joint return. Every independent
pair of sites has row union $A\cup B$, and the three sites are not
independent. This proves the new cap in every case. The old triangle
has disappeared and no new marks arose, a descent.

In particular $F$ is nonempty and each member $pq$, $p\in A,q\in B$,
gives an induced four-cycle $u,p,q,v$. There is more information than
nonemptiness. Every intrinsic $(C+k)$-set $W$ in $H'$ with $k>0$
must contain a crossing, and satisfies
$$
                  |W\cap A|,\ |W\cap B|\ \ge k+1.
$$
Remove either row and use the single-return bound. If $W$ contained
no crossing it would already be safe in $H$.

**One crossing inside a witness.** Suppose $|W|=C+1$ and it contains
just one erased pair $pq$ (in particular this applies when $|F|=1$).
Then $W-p,W-q$ are intrinsic tops of $H$. The near $R=W-\{p,q\}$
already blocks $u$ and $v$ individually. Indeed $W-p=R+q$ blocks $u$
and $q$ is a non-neighbour of $u$, and symmetrically for $v$.
Thus $R$ meets *every* allowable choice of either row, even after
changing shores. If $p$ or $q$ is nonadjacent to $w$, the same proof
shows $R$ blocks $w$ too. In particular this holds when the crossing
uses a bare neighbour of $u$ or $v$. If $pq$ was marked in $H$, $W$
must contain a triangle on $pq$ in $H$, since that is the only possible
old conflict. These are intrinsic witnesses in a graph with three
vertices removed. The single weak-edge witness of [Links §4](README.md)
does not provide them.

**Two degree-six endpoints.** Each of the exclusive marked links is
a four-point path. Taking either shore together with the original bare
neighbours gives four choices of $(A,B)$, all subject to (3).
Crossings using bare neighbours can serve more than one choice. If
none do, the four choices need at least four distinct crossing edges.

Suppose also $m(w)=7$. The exact pattern on the immediate link is
forced. Remove the star of $u$ by §2 and then the pentagon star of
$v$. No column between surviving vertices vanishes. In particular
the five remaining marked neighbours of $w$ induce a pentagon. In it
the two contacts of $u$ are nonconsecutive, as are the two contacts
of $v$, and the pairs are disjoint. Up to symmetry write the cycle
$a,b,c,d,e,a$ with pairs $\{a,c\}$ and $\{b,d\}$. Thus $ab,cb,cd$
are three of the required crossings. The points $a,c$ are opposite
ends of the four-point path at $u$ and $b,d$ are opposite ends at
$v$. For the choice with $a,d$ in the two rows, the only possible
crossing wholly in $N_G(w)$ would be $ad$, which is absent.
So at least one crossing uses a point outside $N_G(w)$, and (3)
requires an over-cap witness using such a crossing.

The proof of (3) is an auxiliary edit of the host. When the two rows
are already anticomplete one can even use a **two-site** replacement
if the exclusive link at $u$ is bipartite and $A$ uses one whole shore.
Delete $u,w$, leaving $v$. Give one new site $B_u$ plus the opposite
shore and $v$, and the other $A\cup B$. Leave them nonadjacent. Each
row hits tops by $u$ (the point $v$ is isolated in its remaining link).
A near missing both omits $v$, lies intrinsically in $H$ provided it
does not rely on $v$ for any edge, and must be checked for this last
issue. If $B$ covers **all** exclusive link edges at $v$, it misses
any such edge and both $u,v$ return, impossible. For this two-site
version impose that full cover explicitly. It holds for the path shores
above. Equation (3) needs only the still-marked edges.

### Joint order test for two degree-six endpoints

Write $U,V$ for the exclusive four-point paths at $u,v$, respectively.
Define
$$
 \Delta_2=M_3(C)-M_3(C-2),\qquad
 \sigma_2=b(u)+b(v)+6-\Delta_2.
$$
Then $\sigma_2\ge0$. At equality **each** of the four end edges of
$U,V$ satisfies a two-vertex degree bound, even without equality in
the single-vertex order test.

To see this, anchor $u,v$ together. Remove the triangle, both bare
neighbourhoods, and all path vertices except a chosen independent
pair in each of $U,V$. The two exclusive neighbourhoods are disjoint.
Every intrinsic safe set of what remains can take both anchors in $G$.
Thus its order $M_3(C-2)-\sigma_2$ is at most $M_3(C-2)$.

Now take $\sigma_2=0$. For an end edge $ij$ of $U$, retain three
points in $U$, namely $i,j$ and the far endpoint. The only potential
conflict when adding the anchors is $ij$. The induced graph now has
order $M_3(C-2)+1$. Exactly as in §3, this edge must remain marked
and no split assignment can make it positive.

For a chosen independent pair $K$ in $V$, let $f_l(K)$ count the
original marked contacts of $l$ in $B_v\cup(V\setminus K)$, for
$l=i,j$. The end of $U$ loses marked contacts to $u,w$, and its
partner loses marked contacts to $u$ and the omitted interior point.
The losses $f_l(K)$ are additional. Applying the two residual link
arguments of §3 gives, simultaneously for every $K$,
$$
 \min_{l=i,j}\big(m(l)-f_l(K)\big)\ge7,\qquad
 \max_{l=i,j}\big(m(l)-f_l(K)\big)\ge8.
$$
Interchange $U,V$ for the two opposite end edges. In particular, any
path point with a marked crossing has degree at least eight. Each
point on the other path can be omitted by some independent pair.
When $m(w)=7$ the three forced crossings on the pentagon are marked
via $w$ and cover all four ends, proving the assertion in §1.
This uses the actual two-step difference, with no assumption comparing
it to twice the one-step difference.

## 5. Coupling the two private witnesses at the third vertex

Take $s=w$ in the table, so $\{u,v\}=\{2,5\}$. Minimality on erasing
$25$ gives a bare-free set $W_2$ of size $C+1$ with sole triangle
$s52$. Erasing $s5$ gives such a set $W_0$ with sole triangle $s50$.
Indeed the only other lost triangle would be $s52$ and $25$ becomes
bare. Write
$$
 W_i=\{s,5,i\}\cup T_i,\qquad |T_i|=C-2,\qquad i=0,2.
$$
These statements hold for **every pair** of choices from the two
witness families. The existence and distinction of the two families
also appear in [37 §5](https://github.com/Drefetr/open-math-agents/blob/43a8d15d6ae446ed1e90314cde3b60411534abe5/RamseyRelative/Parallel/37-descent/README.md).

Only 4 can belong to $T_2\cap N_G(s)$, and only 3 to $T_0\cap N_G(s)$.
All other neighbours would give a bare pair or a second triangle.
In particular $0\notin T_2$ and $2\notin T_0$. In fact $2$ is
incompatible with $T_0$ alone. Otherwise $T_0+2+0+5$ is safe. Here
$20$ is absent, $25$ is marked with only witness $s$ off the set,
and $T_0+0+5$ is safe.

Put $P=T_2\setminus T_0$ and $Q=T_0\setminus T_2$. They have equal
positive size. The following three bipartite graphs all have perfect
matchings. The last column specifies the domain in which to look for
a third point of a triangle.

| First class | Second class | Domain |
|---|---|---|
| $P+\{2\}$ | $Q+\{0\}$ | $(W_2\cup W_0)-s$ |
| $P+\{2\}$ | $Q+\{0\}$ | $(W_2\cup W_0)-5$ |
| $P$ | $Q$ | $(W_2\cup W_0)-\{0,2\}$ |

Use a cross pair when it is $G$-bare or it belongs to a triangle in
the indicated domain. Do **not** recompute bare pairs on these domains.
These are exchanges between ambient safe maxima. In each row delete
the indicated points from each witness, obtaining maxima $X,Y$ with
differences the two classes. For any $U\subseteq X-Y$ add it to $Y$
after deleting its indicated neighbours in $Y-X$. Any new conflict
would have to meet both differences, so this is safe. The cap implies
Hall's inequality. In the first two matchings $2$ cannot match $0$.
Thus if $P=\{p\}$, $Q=\{q\}$ the three pairs $2q,qp,p0$ are mandatory
conflicts, the outer two in **each** of the first two domains.
Different triangles may certify the same pair.

## 6. Remaining case and reproduction

At a six-point link a concrete next obstruction is the range
$b(s)\ge\Delta-2$. Already at $b(s)=\Delta-2$ the order test of §3
requires five retained points. For example on deleting label 0 from
the six, it asks to make the still marked edges of the path
$12,23,34$ bare **simultaneously** in the induced graph. Three
individual assignments need not do this. Even at $b(s)=\Delta-3$,
both forced pairs could have large links. For two low endpoints the
four crossing tests could still have over-cap witnesses. These gaps
prevent an exclusion of degree six in general, hence also of weak
edges at arbitrary degree.

This is a paper follow-up to
`257a3163b0c4522182dbb89860a0400ca8163296` on
`research/rr-38-exchange`. The synthesis base remains
`382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`. Report 37 was read at
`43a8d15d6ae446ed1e90314cde3b60411534abe5` without merging.
There is no new solver, finite nonexistence computation or kernel
proof. To reproduce the small label lists from the repository root
with Python 3.12, Bash and GNU timeout, run

~~~bash
(ulimit -t 5 -v 131072 && timeout 10s python3 -B RamseyRelative/Parallel/38-exchange/Links/weak_labels.py)
~~~

The input is the labelled links of §1, the pentagon and two path
endpoint pairs of §4 and the two triangles of §5. [weak_labels.py](weak_labels.py) checks
the finite labels and prints the following. The proofs above do not
depend on a search.

~~~text
four retained: 1245 -> 12, 1345 -> 34
third vertex: possible link remainders for 2 and 0 are 4 and 3
two endpoints: 10 ordered disjoint pentagon pairs, 3 crossing cells each
~~~
