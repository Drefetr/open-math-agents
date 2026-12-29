# 53 · Two forced edges at a weak triangle

**Paper results.** The configuration is excluded if the six marked
neighbours of $s$ have total marked degree at most **47** when $s$ is
the third vertex, or at most **45** when $s$ is an endpoint. In both
cases the two adjusted pair bounds of 38 cannot be tight together.
There is also a crossing test independent of those degree bounds.
It links private sets on the two edges to an obstruction at a common
neighbour of $2,3$. Each pair also forces exterior contacts
with the neighbourhood of $b$ (§8). The general exclusion remains open.

## 1. Host, labels and results

Write $M(q)=R(3,q+1)-1$. Work at the least cap $C$ failing the
order comparison with $M(C)$ for finite simple $K_4$-free graphs.
Use order $n=M(C)+1$, minimize the number of marked edges, then
maximize the number of bare edges. An edge in a triangle is marked,
one in exactly one triangle is weak, one in at least two is thick,
and one in none is bare. Intrinsically safe sets avoid the triangles
and bare edges of the graph under test. The maximum size in $G$
is at most $C$. Ambient safety below uses the original $G$.
Intrinsic safety on an induced subgraph implies ambient safety.

The degree results also hold with **all** these optimizations and
the smaller-cap induction taken within the class signable after at
most one vertex deletion. A good signing gives each marked
edge one of two signs, with both present on every triangle.
Sections 6 and 8 specify the scope of the crossing results in this class. None of the general
results assumes a signing deletion.

Suppose $s$ is on a weak triangle, with **exactly six marked**
neighbours and just one bare neighbour $b$. Write $m(v)$ for marked
degree. By [38, Weak §§1–2](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Links/Weak.md)
we have the following full link, with $b$ isolated. Put
$D=\{01,12,23,34,40,05\}$. These edges are thick.

| Case | $I$ | Weak edge | Edges on the six neighbours |
|---|---:|---|---|
| Third vertex | 1 | $25$ | $D$ and $25$ |
| Endpoint | 0 | $s5$ | $D$ |

In the first row $25$ has only the witness $s$, so it is bare whenever
we delete $s$ and retain its endpoints in an induced graph. In the
second row $25$ is absent. In particular a proof using just $D$ after
that deletion need not distinguish the two rows. No extra thin spokes
are allowed.

Let $P=V(G)\setminus N_G[s]$. For each $i=0,\ldots,5$ put
$$
 F_i=\{x\in P: ix\text{ marked in }G\},\quad k_i=|F_i|,\qquad
 W_{ij}=F_i\cap F_j\quad(ij\in D).
$$
Use $G[F_i]$ for the graph on these contacts. It is triangle-free.
$W_{ij}$ is precisely the set of common neighbours in $P$.
It is nonempty by thickness and independent by $K_4$-freeness.
No common neighbour other than $s$ lies outside $P$. We have
$$
 (m(0),\ldots,m(5))=(k_0+4,k_1+3,k_2+3+I,k_3+3,k_4+3,k_5+2+I).
$$
In particular $k_0\ge3,\ k_5\ge4$ by 38 §2.

**Theorem 1.** Simultaneously,
$$
 \sum_{i=1}^4 k_i\ge19,\qquad \sum_{i=0}^5 k_i\ge28.
$$
Equivalently $m(1)+\cdots+m(4)\ge31+I$ and
$\sum_{i=0}^5m(i)\ge46+2I$. If $k_0=3$ or $k_0=k_5=4$, then
$k_2+k_3\ge10$ as well. The previous total bound at this bare
degree was $43+2I$.

In the general optimization, Theorem 2 (§6) uses $H=G[P\cup\{1,4,5\}]$. In particular,
if the exclusive neighbourhoods of $2$ and $3$ in $H$ are anticomplete,
there must be a common neighbour $z$ of $2,3$ missing $1,4$ (also $5$ if $I=1$) and a
path $x,v,t$ in $N_H(z)$ with exactly $x$ in those exclusive
neighbourhoods. The edge $xv$ must remain marked in $H-z$.
Section 6 gives a stronger statement and the witnesses.

## 2. The order test with a moving deletion

Use [48, Gap](../48-synthesis/Gap.md) and
[Bridge §§1–2,6](../48-synthesis/Bridge.md). We have $C\ge8$ and
$M(q+1)\ge M(q)+4$ for $q\ge3$. Put $p=C-1$. Every ambient-safe
subset of $H$ can take $s$ in $G$, since $1,4,5$ are independent.
Thus $M(C)-4=|H|\le M(p)$, giving equality, gap four and
$|P|=M(p)-3$. Every deletion of at most three labels from $H$
leaves an intrinsic $p$-set by the gap at $p$ and smaller-cap
induction. This includes a top on $P$ itself.

For $J\subseteq\{0,\ldots,5\}$ and $Y\subseteq P$ let
$Q(J,Y)=G[(P\setminus Y)\cup J]$, recomputing all marks.
Whenever $|J|-|Y|\ge4$, this graph has order greater than $M(p)$.
The two choices $J=1245,1345$ with $Y=\varnothing$ restore $2,3$
to $H$ separately. Here and below a string of labels denotes a
set when used for $J$. Every intrinsic $C$-set in these two graphs
contains $12,34$ respectively, the only possible obstruction to
adding $s$. In particular each has such a set, and the indicated
edge is marked.

**Spoke test.** For *every* such $J,Y$, the following assignments
are impossible. At each $i\in J$ either leave its exterior spokes
blank or two-colour $G[F_i\setminus Y]$ properly with signs. A
colour at $x$ signs $ix$. For each $ij\in D[J]$ and each
$x\in W_{ij}\setminus Y$ require at least one of $ix,jx$ negative.
Call this paying $ij$. No condition is imposed on a pair outside
$D[J]$.

Indeed, give every edge of $D[J]$ the positive sign. Discard signs
on edges already bare in $Q(J,Y)$, keeping those edges. Each touched
triangle is split. A triangle with one label in $J$ uses a link
edge in the two-colouring if touched, and one with two labels
is paid. There are none on three labels or through a surviving
$25$. Erase only negative marked edges. Every positive edge becomes
bare, every lost triangle has a retained bare edge, and old bare
edges persist. Thus every intrinsically safe set was safe before
and avoids all $D[J]$ pairs and any $25$. It can take $s$ in $G$,
giving cap $p$ at impossible order. This also proves the usual
prohibition on any partial signing touching the unique required
edge in either restoration, by flipping to keep that edge.

All these tests work in the distance-one class. Restriction and
edge erasure introduce no triangles, so the old signing after its
deletion restricts, discarding signs no longer needed. The same
observation applies to the minimality arguments in 38. Induction
here supplies only an order bound.

We will also use that the graph on the marked neighbours of $0$
other than $s$ is nonbipartite. Here is the precise inheritance
argument from [37, Incidence](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md)
and 38. No nonempty partial signing splitting every touched triangle
in $G$ exists by marked minimality and the same erasure proof.
For $I=1$ first remove the column $25$ and its triangle, which
can always be signed backwards if touched. Remove the star at $s$
and its triangles, retaining every other marked column. A partial
signing lifts. If a pentagon edge is signed, alternate the spokes
on the path omitting it, with both ends opposite that edge.
Otherwise leave the five spokes blank. At $5$ give the leaf spoke
the opposite of the parent spoke if signed, or of $05$ if signed,
leaving it blank if neither is signed. Restore $25$ last if needed.
A bipartite link at $0$ in the reduced system would allow a nonempty
partial signing of its spokes by shores. This link is exactly
$G[F_0\cup\{1,4,5\}]$, since none of its edges was $25$.

## 3. Paying one edge and coupling two tight pairs

We give the details of the small colourings. An independent subset
of a triangle-free graph on at most four vertices can all be made
negative unless the graph is a four-vertex path and the subset
contains both ends. Indeed each component is bipartite, and failure
requires an odd path between two prescribed nonadjacent vertices.
It must have length three and there is no possible chord. In
particular with at most three vertices there is no exception.
A nonbipartite triangle-free graph on five vertices is a pentagon.
On a pentagon, for any fixed independent set there is **at most one**
vertex whose deletion prevents making all surviving members negative.
That vertex would have to be the common neighbour of the two
prescribed ends of the remaining path.

Call an edge $ij$ of $D$ payable alone if we can pay it by the
two exterior spoke families with $Y=\varnothing$, ignoring other demands. This
does not require signing in the original host.

* If $ij$ is not payable alone, $k_i,k_j\ge4$. At $k_i=4$,
  $G[F_i]$ is a four-vertex path with ends exactly $W_{ij}$.
  Otherwise $i$ alone could pay. Now $G[F_j]$ must be nonbipartite.
  If bipartite, make one common point negative there and the other
  negative at $i$. Thus $k_i+k_j\ge9$ and equality forces the
  path at one end and a pentagon at the other.
* In particular any edge with both counts at most four is payable
  alone. For $12$ and $34$ payment alone is impossible by the two
  restorations. These conclusions recover the tight local cases
  of 38 §3.

**Simultaneous obstruction.** Suppose both pair sums equal nine.
Retain $J=12345$, with the extra deletion of a single
$y\in W_{23}$. We must pay $12,23,34$ simultaneously. The set
$W_{23}$ has size one or two since both inner graphs at $2,3$
are paths or pentagons as above. The spokes at $5$ stay blank.

On each side let $i$ be the inner label ($2$ or $3$), $j$ its
outer mate ($1$ or $4$). For either choice of $y$ we can pay $ij$.
At a path on the inner label, deleting $y$ leaves at most three
points, so all remaining $W_{ij}$ can be negative there. At a
pentagon on the inner label, make one surviving common point
negative there, and use the outer path for the other if needed.
This suffices for $|W_{23}|=1$.

For $|W_{23}|=2$ it suffices that **one** side can choose which
point to delete and make the other point $x$ negative at its inner
label, while still paying its own edge. Fix that side.

* At an inner path, $W_{23}$ contains a path end since the two
  internal vertices are adjacent. Keep this end as $x$. It belongs
  to $W_{ij}$, already paid at $i$.
* At an inner pentagon, if $W_{23}$ meets $W_{ij}$, delete a common
  member. The outer label can now pay the lone remaining demand
  of $ij$, and the inner label can make $x$ negative.
* Otherwise $x$ is internal on the path left by deleting $y$ since
  $x,y$ are nonadjacent. Make $x$ negative. If neither point of
  $W_{ij}$ is negative, they must be precisely the two pentagon
  neighbours of $x$, the opposite shore. This cannot hold for both
  choices of $x$ because distinct pentagon points have distinct
  neighbourhoods. Keep the successful choice of $x$,
  and let $j$ pay any remaining point.

The two sides now agree on the deleted label and pay all three
edges, contradicting §2. Thus $\sum_{i=1}^4 k_i\ge19$.

## 4. The middle edge and the full sum

**If $05$ is payable alone, then $k_2+k_3\ge10$.** In fact use
$J=0235$ without an exterior deletion. The other demand is $23$,
and the two spoke families are disjoint as sets of edges even
when they use the same exterior points. Hence $23$ is not payable
alone. Suppose its sum is nine. Call its path end $i$ and its
pentagon end $j$, meaning the labels with those exterior graphs.
The outer mate of $i$ on $12$ or $34$ shares exactly the same
two path ends with $i$ as $j$ does, by §3 applied to that forced
edge. Delete one $y$ of those two points and retain $12345$.
At $i$ make the surviving end negative, paying both incident
demands. At $j$ we can make all surviving common points with
its own outer mate negative by choosing $y$ to avoid the at most
one bad pentagon deletion. This contradicts §2.

It remains to show that the total of the $k_i$ is at least 28.
It suffices to treat $k_0+k_5\le8$ by §3.

**Case $k_0=3$.** The graph on $F_0$ has at most one edge. A
three-vertex path would make $G[F_0\cup\{1,4,5\}]$ bipartite
because each of the three independent labels has an independent
neighbour set in the path, contained in one shore. This contradicts
§2. For $i=1,4$ use $0135,0245$ respectively. Their only
demands are $0i,05$. At $0$ one can pay either one in full while
leaving at most one exterior point positive, since there is at
most one edge. If the other label's exterior graph were bipartite,
it could make that one point negative if necessary. Consequently
$k_1,k_4,k_5\ge5$. Also $05$ is payable alone. This gives
$3+5+5+5+10=28$.

**Case $k_0=k_5=4$.** Again $05$ is payable alone, so
$k_2+k_3\ge10$. If both $k_1,k_4\ge5$ we are done. Suppose
$k_1=4$, reflecting $1,2,3,4$ if necessary. This reflection
is used only on the demands $D$ in §2. Any extra weak pair
is still bare and imposes no spoke demand.

In $0135$, for every proper signing on $F_0$ at least one
of $1,5$ cannot make the positive common points negative.
Otherwise we could pay both edges. Since each has just four
points, that obstruction requires **two** positive common
points, the ends of its path. In particular there cannot be
a signing with at most one positive point. Some signing has
at most two by flipping, so take one with exactly two and
also its reverse. Different labels must obstruct the two
choices, because each obstructing pair is fixed. Hence
$$
 A=W_{01},\quad B=W_{05}
$$
are the two disjoint shores of size two covering $F_0$.
Indeed each common set lies in its four-vertex path and
contains both ends, so equals those ends. Moreover $A=W_{12}$
by §3. The set $W_{04}$ must meet both shores, or the link at
$0$ in §2 would be bipartite. Thus $k_4\ge5$, since at
$k_4=4$ the identical argument with $0245$ would give
$W_{04}=A$.

We claim $k_2\ge6$. If $k_2=5$, its graph is a pentagon by
$12$. Use $J=01235$ and delete a point $y$ of $A$ avoiding
the at most one bad deletion for $W_{23}$ on this pentagon.
Label $2$ pays $23$. Label $1$ pays both $01,12$ at the one
remaining point of $A$. Label $0$ pays $05$ on $B$, a
contradiction.

Finally, $k_3+k_4\ge10$. The only equality at nine still
possible is $k_3=4,k_4=5$. The independent set $W_{04}$
cannot contain all four points of $F_0$, since then that graph
would have no edges, contrary to the nonbipartite link at $0$.
Choose a shore on which it has just one point $y$. Retain
$01345$ and delete $y$. At $0$ make the **other** shore negative,
paying $04$ and the demand of that shore. The label for the
chosen shore ($1$ or $5$) can pay its one remaining point.
For $34$ both exterior graphs now have at most four points
as $y\in F_4$, so they can pay that edge together. This is
again forbidden. The count is at least $8+4+6+10=28$,
proving Theorem 1 in both classes.

## 5. Comparing actual maxima

We now keep track of witnesses. Write $Q_i=G[H+i]$ for $i=2,3$,
where addition of labels denotes union with the vertex set.
Let $R_i=N_G(i)\cap V(H)$ and put
$$
 Z=R_2\cap R_3=W_{23},\quad A_i=R_i\setminus Z,\quad
 A=A_2\cup A_3,\qquad R=A\cup Z .
$$
These include bare contacts. In particular $1\in A_2$, $4\in A_3$.
When $I=1$, also $5\in A_2$ and it misses $R_2$ by weakness.

Take **any** intrinsic $C$-sets $T_2+2,T_3+3$ of $Q_2,Q_3$.
Here $T_i$ is an intrinsic $p$-set of $H$. A selected $i$ cannot
supply the only witness for a selected old edge without making a
triangle. Conversely, for an intrinsic $H$-top $T$, the exact
additional conditions for $T+i$ to be intrinsic in $Q_i$ are
that $T$ miss the isolates of $H[R_i]$ and contain no edge of
$H[R_i]$. This is because a spoke $iu$ is marked in $Q_i$
exactly when $u$ is nonisolated there. In particular $T_2$ contains
$1$ and, in the third-vertex case, omits $5$. The set $T_3$ contains
$4$. Adjoining $s$ gives bare-free $(C+1)$-sets with just $s12$
and $s34$ respectively. Call such sets private for their triangle.

Let $X=T_2\setminus T_3$, $Y=T_3\setminus T_2$. Each row below
has a perfect matching across the two classes. Use an ambient
bare pair or two points belonging to a triangle **in the specified
domain** as a matching edge.

| First class | Second class | Domain |
|---|---|---|
| $X$ | $Y$ | $T_2\cup T_3\cup\{s\}$ |
| $X+2$ | $Y+3$ | $T_2\cup T_3\cup\{2,3\}$ |

Indeed compare the ambient maxima $T_i+s$ in the first row,
$T_i+i$ in the second. For any two ambient maxima one may add
a subset of the first difference to the second maximum after
deleting its conflict neighbours in the opposite difference.
Every new conflict meets both differences. The cap gives Hall's
inequality, as in [38, Weak §5](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Links/Weak.md).
In particular, unless $Z$ meets $T_2\cup T_3$, the second matching
must match $2$ into $Y$ and $3$ into $X$.

These tests include the tops surviving deletions. For **every**
$D'\subseteq V(H)$ of size at most three take any intrinsic
$p$-set $L$ of $H-D'$. Then $L+s$ is another ambient maximum
for both matching comparisons. In particular choose $D'=145$.
Now $L\subseteq P$ and every member of $012345$ is blocked by
$L$ alone, meaning it cannot be added in ambient safety. Otherwise
it and $s$ could both join $L$. For any $U\subseteq L$ the labels
individually admissible on $L\setminus U$ have link independence
at most $|U|$, by taking an independent selection together with $s$.
Thus removing a single point can free at most two labels, adjacent
if two. The following construction forces a common $H$-top with
additional simultaneous demands when the two contact sets pass the
row tests below.

## 6. A crossing forced by moving common neighbours

**Theorem 2.** In the general optimization, suppose the following
conditions hold on the one row $R$.

1. $H[R]$ is triangle-free, and every edge in it is marked in $G$.
2. Every $G$-bare contact in $H$ of either $2$ or $3$ is isolated
   in $H[R]$. For $I=1$ require $5$ isolated there too.

These conditions hold in particular when $A_2,A_3$ are anticomplete.
Indeed in that case any edge or triangle in the row lies wholly
in some $R_i$. A common contact lies on a triangle with $2,3$,
and $25$ in the third-vertex case has no witness in $H$.

Then there are an intrinsic $H$-top $T$, a point $z\in T\cap Z$,
and distinct $x,v,t\in N_H(z)$ with the following properties.

* $T$ contains $1,4$ and omits $5$ if $I=1$. Both $T+2$ and
  $T+3$ are ambient-safe maxima. In particular $T+s+2$ and
  $T+s+3$ are private for $s12,s34$ on exactly the same $T$.
* $z$ misses $1,4$ and also $5$ if $I=1$. We have
  $x\in (A\cap P)\setminus T$ and $v,t\notin R$.
  There is a path $x,v,t$ inside $N_H(z)$, with $xv$ still
  marked in $H-z$. The proof forces $z,x,v$ together in a
  second intrinsic witness after specified edits.

Thus even one common point which can stop the joint return of
$2,3$ needs a further crossing in its own link when $|Z|=1$.
This is separate from the paths used for the two-label rows in
[37, Six §§2–3](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Six.md).

### Proof

For $Y\subseteq Z$ construct $K_Y$ on $H$ and one extra vertex $a$.
Keep the **same** row $N(a)=R$ throughout. Erase from $H$ just
the edges between $Y$ and $A$. Because $Z$ is independent,
$ay$ is now bare for every $y\in Y$. The graph is $K_4$-free
by the row test and has order $M(p)+1$. By induction it has an
intrinsic $C$-set. We give the class check separately below.

First consider any intrinsic $C$-set $T+a$. It avoids $Y$ on
its old part, so no erased pair has both endpoints there. Every
edge inside $T$ has a witness in the old part of the graph
because $a$ was selected. In particular $T$ is intrinsically
safe in $H$. It admits each of $2,3$ in $G$ separately. A
bare contact would be an isolate of the row, and any original
link edge within $T$ would still make a triangle at $a$.
Thus $T$ must contain $1,4$, since otherwise $s$ could join
one of these returns. In the third-vertex case the other possible
blocker $25$ is excluded by isolation of $5$. This proves
the private assertions. The joint return would give size $C+1$,
so $T$ contains a member of $Z\setminus Y$ completing $23$.
Every such member misses $1,4$ by the individual returns, and
misses $5$ when $25$ is weak.

Start with $Y=\varnothing$. No intrinsic $C$-set can omit $a$
at this step. Its old part would be ambient-safe by condition 1,
and could take $s$. Whenever no intrinsic $C$-set omits $a$,
take one $T+a$ and choose **any** $z\in T\cap(Z\setminus Y)$.
Move to $Y+z$. This process must reach a first step with an
intrinsic $C$-set $B$ omitting $a$, since $Y=Z$ rules out
every $T+a$. Use the $T,z$ of the last move.

The only change from $K_Y$ to $K_{Y+z}$ erased the edges
from $z$ into $A$. Each was marked in $K_Y$ via $a$.
The set $B$ failed safety before that move, when all bare edges
inside it would have stayed bare. Thus it contained a triangle
$zxv$ using an erased edge $zx$, $x\in A$. Since $a\notin B$
and the row is triangle-free, $v\notin R$. Now both $xv$ and
$zv$ must be marked in $K_{Y+z}$. A witness for $xv$ cannot
be $a$ or $z$, giving markedness in $H-z$. A witness $t$ for
$zv$ cannot be $a$ or belong to $R$, since $z$ has lost all
its old row neighbours and $v$ misses $a$. This gives the
asserted path. In particular $t$ lies outside $B$, since $zvt$
is a surviving triangle. Finally $x\notin T$ by the triangle $azx$
before the move, and $x\in P$ since $z$ misses the labels in
$A\setminus P$. This proves the theorem.

### Class and marking checks

In the distance-one optimization the same conclusion holds provided
$K_\varnothing$ belongs to that class. Every later graph is obtained
from it by erasure. Here is a sufficient check when $A_2,A_3$ are
anticomplete. If the deletion is $2$ or $3$, delete $a$ instead
and sign the restriction to $H$. Otherwise restrict the given
signing after the old deletion to $H$, omitting that deletion
if outside $H$. Copy the surviving signed spokes of $i$ onto
$a$ for contacts in $A_i$. At each surviving $z\in Z$ use
the sign from side $i$ if it has a surviving neighbour in $A_i$.
If both sides request a sign, require them to agree. Every new
triangle is then a copy of a split triangle. Ignore unused signs.
In particular the check is automatic if no common point sees
both exclusive sets. Without a class check we use unrestricted
induction only.

Even without any agreement, under anticompleteness the **path**
conclusion without the common-top assertion or the nonadjacencies
to $1,4$ follows in the distance-one class by using $K_Z$ directly.
The same signing works there since all $az$ are bare. Its intrinsic
$C$-set must omit $a$ and cannot be safe in $K_\varnothing$.
Every erased pair was marked there, so the same triangle and
surviving-witness argument applies for some $z\in Z$. In this
weaker version $x$ need only lie in $A$.

Bare rows in a bare replacement must be independent in the whole
recomputed host. Our site $a$ can have triangles. In particular
one cannot infer that both $T+i$ are intrinsic in $Q_i$. For the
exact check, since $T$ admits both labels ambiently, it remains
only to test avoidance of the isolates of $H[R_i]$ for each $i$
separately. Under anticompleteness an exclusive point of $T$
already passes that test on its own side, since its spoke to $a$
needed a witness there. At a common point the witness might have
come exclusively from the other side.

## 7. The common body and the original private sets

Keep the $T$ conclusion of Theorem 2. Put $U=T\setminus\{1,4\}$,
of size $C-3$. This is a single body for the three ambient maxima
$$
 U+\{1,4,s\},\qquad U+\{1,4,2\},\qquad U+\{1,4,3\}.
$$
In particular $z\in U$. The body $U$ alone blocks $b$, since
$b$ misses $1,4,2$. Whenever $5\notin T$, it also blocks $5$.
Otherwise $5$ could join the first maximum, as $s5$ is marked and
$5$ sees neither $1$ nor $4$.

For any $r\in P\setminus U$ admitting $U+r$ in ambient safety,
$$
 r\in W_{12}\ \cup\ W_{34}\ \cup\
        (P\cap N_G(1)\cap N_G(4)).
$$
Indeed all four labels $1,2,3,4$ are admitted individually on $U$.
Those missing $r$ remain admitted on $U+r$. They must form a
clique in $1234$, since two nonadjacent ones could join $U+r+s$
and exceed the cap. Here $U$ is in $P$ except possibly for $5$
in the endpoint case, and that $5$ has no link edge to these four.
The complement of a clique of this path contains one of the pairs
$12,34,14$, proving the claim. In particular if a top on $P$
from §5 contains $U$, **both** refill points must obey this
restriction. We do not assume a maximum through $U$ on $P$.

Compare the private sets of [38, Weak §5](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Links/Weak.md).
At the third vertex there are private sets on $s25$ and $s05$.
Erase $25$ for the former and $s5$ for the latter. Marked
minimality forces a newly safe $(C+1)$-set, and in the second
erasure $25$ becomes bare so only $s05$ can be its old triangle.
At the endpoint erasing $s5$ forces the private set on $s05$.
In both cases every such private set, stripped of its three
triangle vertices, admits $5$ individually. When $5\notin T$
this stripped set must omit at least one member of $U$, by the
blocker just proved. In particular this applies to **both**
families at the third vertex. For further comparisons, dropping
any one triangle vertex instead gives an ambient maximum, so the
Hall test of §5 applies to each of these maxima against all three
displayed ones and every $L+s$. No intrinsic persistence of these
private sets under a different deletion is presumed.

## 8. Crossings to the bare neighbour

Here is a separate unconditional test in the general optimization.
It uses the representation idea of [37, Six §2](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Six.md)
only on traces with a specified label present. Write
$B=N_G(b)\cap P$ and $E_i=N_G(i)\cap P$, including all bare
contacts. Count an edge from $E_i$ to $B$ if one endpoint
is in $E_i$ and the other in $B$, allowing overlap.

**Theorem 3.** Each of $12,34$ has an end $j$ with an edge from
$E_j$ to $B$. If just one end has such edges, it has at least
three, with the path structure below. The sole exception to
this latter conclusion is allowed when $I=1$, just end $1$ of
$12$ has edges, and $E_5\cap B\ne\varnothing$.

Use each line of the table separately. In the last line only,
when $I=1$ assume $E_5\cap B=\varnothing$.

| $i$ | $j$ | $J$ |
|---|---|---|
| $3$ | $4$ | $145$ |
| $4$ | $3$ | $135$ |
| $1$ | $2$ | $245$ |
| $2$ | $1$ | $145$ |

Suppose no edge runs from $E_i$ to $B$. We claim there is a
path $t,q,r,w$ in $G[B]$ with $q,r\in E_j$, $t,w\notin E_j$,
and both $tq,rw$ marked already in $H_J=G[P\cup J]$.
All three edges then run from $E_j$ to $B$. Applying the two
directions proves Theorem 3, using the third line without any
extra condition even in the exceptional case.

Put $K=B\cap E_j$, $D'=B\setminus K$. Let $L\subseteq K$
consist of points $q$ with $bq$ bare in $G$ or with $qt$ marked
in $H_J$ for some $t\in D'$. If $L$ contains an edge $qr$,
neither $bq$ nor $br$ is bare and the required path follows.
The two outside points are distinct because $G[B]$ is triangle-free.

If $L$ is independent, add one site to $H_J$ with row
$$
 \{j\}\cup E_i\cup D'\cup
 \{q\in L: jq\text{ is marked in }G\}.
$$
In the last line when $I=1$ include also $5$ as an isolate.
Indeed $5$ misses $j$, $E_i$ by weakness and $B$ by hypothesis.
This row is triangle-free. Away from $j$ its two main pieces
are subsets of neighbourhoods with no edges across. Inside
$N_G(j)$ the part from $E_i$ is independent by $K_4$-freeness
at $ij$, and the additional points from $B$ are independent
by the choice of $L$. Every edge in the row is marked in $G$, including $j$ to
any neighbour in $E_i$ via $i$. In the third line a surviving
$25$ is still bare, since the site misses $5$.

Every safe old trace in the output is therefore ambient-safe
and can take $s$ when the site is absent. For a trace selected
with the site we can return $i$ instead. Its original bare
contacts are still isolates in the row, and every triangle
obstruction at $i$ would occur at the site. If $j$ is absent
we can return $s$ as well. The possible extra $5$ at $i=2$
in the third-vertex case was excluded by the bare site contact.

If $j$ is present return $b$ along with $i$. They are nonadjacent.
To see that $b$ works, its bare contacts in $D'$ are isolates
in the row. A selected $q\in K$ cannot have $jq$ bare in $G$,
and cannot belong to the row since the site and $j$ are selected.
So $q\notin L$, $bq$ is marked, and any edge from $q$ to $D'$
is bare in $H_J$ and remains bare because the site misses $q$.
Two adjacent points of $K$ cannot occur with $j$, and two
adjacent points of $D'$ cannot occur with the site. This
exhausts the possible obstructions at $b$.

The output thus has cap at most $p$ on $M(p)+1$ vertices, a
contradiction. For distance one this construction needs a class
check. For example, if the added row has no edges between $j$
and $B$, all new triangles copy triangles through $i$ or $b$.
Their spoke sets are disjoint since any overlap of $E_i$ and
$B$ is isolated in both exterior pieces and no such overlap
sees $j$. Copy the two sets of spoke signs after the old deletion,
or delete the site if that deletion was $i$ or $b$. This proves
class preservation in this subcase. We make no unconditional
distance-one claim for the conditional return of $b$.

## 9. Handoff and status

For synthesis, use the one-label deletion in §3 before treating
the two restorations separately. It rules out the two tight pairs
even with arbitrary degrees at $0,5$. The $05$ alternative and
the full sum in §4 are additional necessary conditions. In the
general optimization use §6 for a further exclusion whenever the
row tests hold but the indicated marked path is absent. In
particular if $A_2,A_3$ are anticomplete and $Z=\{z\}$, the
two-site construction on $H-z$ needs the indicated crossing at
that very $z$. Apply the exterior crossing test of §8 even if
the merged row fails. For distance one use the precise class
qualifications of §§6 and 8. No signing of an order extremizer
was inferred.

**First open implication.** Even under anticompleteness it remains
to exclude a shared top and a surviving path as in §6. Can the
top through $z$ before the last erasure and the intrinsic set
through $z,x,v$ after it coexist with all the §5 tops? In
particular the latter set may contain conflicts already erased
at earlier common neighbours. Treating it as an old safe set
would lose this distinction. When the row tests fail, the
single merged site itself can create a $K_4$ or promote a required
bare pair. The argument gives no general descent in those cases.
The weak-triangle exclusion and the unrestricted comparison
remain open.

**Provenance.** The refreshed
[research/rr-48-synthesis](https://github.com/Drefetr/open-math-agents/tree/ef91ca1297a9101534ebece183f110f9645d2282/RamseyRelative/Parallel/48-synthesis)
base was `ef91ca1297a9101534ebece183f110f9645d2282`,
exactly the reference, so there were no intervening changes.
Git transport failed certificate verification. The GitHub
connector supplied the commit, trees and readings for an isolated
sparse checkout. The earlier readings were separate blob-checked
copies at `79be93ee8aaaa694c942c6a3cce9547424869259` (37)
and `0d417841f98731f6e04e6562298afb6010e1f94a` (38).
The assigned branch `research/rr-53-weak` was absent at the
initial check. The only added path is
`RamseyRelative/Parallel/53-weak/README.md`.

All new arguments are on paper. There is no search, finite
nonexistence claim, solver output or new kernel result. Thus
there is no computational resource limit or certificate to replay.
The local four-point result of 48 has its own Lean proof. The gap
and order consequences used here are the paper results there.

For a repository check from the published one-commit branch,
the parent test succeeds, the whitespace check is silent and
the name-status diff gives one addition. The last command prints
the full change.

~~~bash
base=ef91ca1297a9101534ebece183f110f9645d2282
test "$(git show -s --format=%P HEAD)" = "$base"
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git diff "$base" HEAD
~~~
