# 53 · Anticomplete exclusive neighbourhoods

**Partial exclusion, on paper.** The single path in [the initial report, §6](README.md#6-a-crossing-forced-by-moving-common-neighbours)
must extend to obstructions on **both** sides of one cut. The
walks below have steps certified by actual safe sets. There is
also a simultaneous two-colour test across the cut. In particular,
when $2,3$ have just one common neighbour $z$ in $H$, we exclude
$m(z)\le6$, and exclude the case where either of the two graphs
in §4 admits the indicated bipartitions. If both inner labels
have just four marked contacts in $P$, the degree bound on $z$
rises to nine. The general anticomplete
case is still open.

## 1. One graph for the comparison

Use [§§1–2 and 5–7 of the initial report](README.md) throughout.
For clarity, take a minimum-marked first failure in the general
class of finite simple $K_4$-free graphs. Intrinsic safety forbids
triangles and edges in no triangle in the graph specified. The
original graph $G$ has safe cap $C$ and order $M(C)+1$, where
$M(q)=R(3,q+1)-1$. Smaller-cap comparison is by order only.
The distance-one qualifications are in §7 below.

The weak triangle has a vertex $s$ with exactly six marked neighbours
and one bare neighbour $b$. The six induce $012340$ and $05$, with
the extra weak edge $25$ exactly when $s$ is third on the weak
triangle. At an endpoint the weak edge is $s5$. Set
$$
 p=C-1,\quad P=V(G)\setminus N_G[s],\qquad
 H=G[P\cup\{1,4,5\}],\qquad R_i=N_G(i)\cap V(H)\quad(i=2,3).
$$
Write $Z=R_2\cap R_3$, $A_i=R_i\setminus Z$,
$A=A_2\cup A_3$ and $R=A\cup Z$. Assume **no edge joins
$A_2$ to $A_3$**. We have $1\in A_2$, $4\in A_3$, and
$\varnothing\ne Z\subseteq P$ is independent. The common
neighbours of $2,3$ in $G$ are exactly $\{s\}\cup Z$.

We have $|H|=M(p)$, $p\ge7$ and $M(p)-M(p-1)\ge4$ by
[48, Bridge §§1–2,6](../48-synthesis/Bridge.md). In particular
the following rule applies to **each** graph we construct on
these labels.

* Every $K_4$-free graph on $M(p)+1$ labels has an intrinsic
  $(p+1)$-set, meaning a safe set of that size.
* In any $K_4$-free graph on $M(p)$ labels, after **any** at
  most three vertex deletions an intrinsic $p$-set survives.
  Indeed the remaining order exceeds $M(p-1)$. That set is also
  safe before those deletions.

Add a site $a$ to $H$ with neighbourhood $R$, giving $K$.
The row is triangle-free because its edges and triangles lie
within one $R_i$, and each $R_i$ is a subset of a neighbourhood
in $G$. In particular $K$ is $K_4$-free. The row need not be
independent. Edges inside it are marked in $G$.

Let $\mathcal T$ consist of $T\subseteq V(H)$ with $T+a$
intrinsically safe of size $p+1$ in $K$. Addition of a point
denotes union. By the first rule and the following argument
$\mathcal T$ is nonempty.

1. Every intrinsic $(p+1)$-set of $K$ uses $a$. Otherwise
   it is ambient-safe in $G$ and can take $s$.
2. For $T\in\mathcal T$, $T$ is intrinsically safe in $H$ since
   $a$ cannot witness a selected edge. Each of $T+2,T+3$ is
   ambient-safe in $G$. Original bare contacts are isolates
   of the row, and a triangle obstruction would occur at $a$.
   When $25$ is weak, $5$ is isolated in the row by the weak
   edge and anticompleteness, so $T$ avoids $5$. Thus $T$ must
   contain $1,4$ to prevent $s$ joining each return, and must
   meet $Z$ to prevent both returns at once. Every selected
   point of $Z$ misses $1,4$. The private sets on $s12,s34$
   are $T+s+2,T+s+3$. Intrinsic safety in the two separate
   restorations is not required.

Choose **any** inclusion-minimal $Y\subseteq Z$ meeting every
$T\in\mathcal T$. Two further choices, $Y=\{1\}$ and $Y=\{4\}$,
work independently throughout §§2–4. In all cases $Y$ is independent
and for each $z\in Y$ there is $T_z\in\mathcal T$ with
$T_z\cap Y=\{z\}$. Below the letter $z$ denotes a member of this
chosen $Y$. Write
$$
 D=R\setminus Y,\qquad X_z^0=N_H(z)\cap D,\qquad
 O_z=N_H(z)\setminus R.
$$
Each $X_z^0$ is independent since the row is triangle-free.

## 2. Critical edges and two witnesses at once

**Theorem A.** There is one graph $J$ obtained from $K$ by erasing
old edges incident to $Y$, leaving the entire site row unchanged.
Use $J$'s marks even when selections are restricted to the old
labels. Then the following properties hold.

* The maximum on the old labels is $p$. Some intrinsic
  $(p+1)$-set $T_0+a$ of $J$ has $T_0\cap Y\ne\varnothing$.
  In fact every such set does. Each $T_0$ is an intrinsic
  $p$-set of $J-a$.
* Put $X_z=N_J(z)\cap D$ and $X=\bigcup_{z\in Y}X_z$.
  We have $X\ne\varnothing$. For **every** $z\in Y$ and
  **every** $x\in X_z$, the graph $J-zx$ with just the edge
  erased has an intrinsic $(p+1)$-set $B_{zx}$ omitting $a$.
  Every such set contains $z,x$ and some $v\in O_z$ with
  $zxv$ a triangle in $J$. The edge $xv$ is marked in
  $H-z$. There is $t\in N_J(z)\setminus B_{zx}$ adjacent to
  $v$ in $J$. Here $t$ may be another member of $X_z$.
* One can take $z\in T_0\cap Y$ in the second assertion. For
  that $z$, **all** $x\in X_z$ are absent from both $T_0$
  and $T_z$. Thus $T_z$ gives an original common top through
  this point, and $T_0$ gives a top through it immediately
  before each of the individual erasures, in the very graph
  defining the old rank.

**Proof.** Among the specified graphs with no old-label intrinsic
$(p+1)$-set, minimize $\sum |X_z|$. The original $K$ qualifies.
Optionally minimize the remaining edge count subject to this.
The order rules give the old rank and a set $T_0+a$. All
differences from $K$ are incident to $Y$, so if this set missed
$Y$ it would be safe in $K$. Deletions can only remove witnesses
for edges whose endpoints are unchanged. This contradicts the
choice of $Y$. For any $z\in T_0\cap Y$, $az$ must be marked,
so $X_z$ is nonempty. A selected $a$ cannot supply a witness to
any edge of $T_0$, proving the intrinsic assertion.

Now $zx$ is marked via $a$ for every retained incidence. Deleting
it forces $B_{zx}$ by minimality. Its only violations in $J$ are
triangles on $zx$ since old bare edges persist. Their third points
are outside $R$ by row triangle-freeness and exclusion of $a$.
In $J-zx$, $xv$ and $zv$ need witnesses. The first uses neither
$z$ nor $a$, and the second uses a point $t$ outside the selected
set. Finally $azx$ excludes $x$ from the two indicated tops. This
proves Theorem A.

This argument permits different choices of $J$. In particular it
still works if one permits erasure **only** of $Y$ to $D$ edges.
We use the larger choice in §4, where some spokes into $O_z$ may
have to go too.

## 3. Coupling with every three-point deletion

Fix an incidence $zx$ from Theorem A, write $B=B_{zx}$ and
$L=B\setminus\{z,x\}$. Work in the old-label domain with **fixed
$J$ marks**. The point of choosing $J$ first is that $L+z$ and
$L+x$ are both safe maxima, as all old violations of $B$ in $J$
use both points. They have order $p$ and $|L|=p-1$.

**At most one** old point $w$ outside $B$ admits $L+w$.
Indeed if it does, $L+w+z$ and $L+w+x$ must both fail.
Thus $w$ sees both $z,x$ in $J$. Two such points would be
nonadjacent by $K_4$-freeness at $zx$ and could both join $L$,
impossible. Furthermore $w$ lies outside $R$ by row triangle-freeness,
so both $wz,wx$ are marked via $x,z$ respectively. Its two
conflicts must therefore be triangles with points of $L$, and
these points are different by $K_4$-freeness.

For **every** $S\subseteq V(H)$ of size at most three, take
any intrinsic $p$-set $Q$ of $(J-a)-S$ supplied by §1. It is
a maximum with the fixed marks as well. For any two such maxima
$U,V$, including $T_0$ and the two maxima above, there is a
perfect matching between $U\setminus V$ and $V\setminus U$ by
bare edges of $J$ or edges of triangles in $U\cup V$.
Indeed adding any subset of the first difference after deleting
its conflict neighbours in the second is safe. Hall's inequality
follows from the rank. This is the exchange of
[38, Weak §5](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Links/Weak.md).

In particular take $S$ containing $z,x$, and delete $w$ too
if it exists. Write $E=L\setminus Q$, $F=Q\setminus L$. Then

* $|F|=|E|+1\ge2$. Otherwise $Q$ refills $L$ with a single
  point not among the possible refills.
* $F$ matches perfectly to $E+z$ in $Q\cup L\cup\{z\}$
  and to $E+x$ in $Q\cup L\cup\{x\}$. The two matchings
  contain an alternating path from $z$ to $x$ since only
  those endpoints have degree one in their multiset union.
  Each member of $F$ also has a conflict with $L$ on insertion
  into $L$, using some point of $E$. Otherwise it would refill
  $L$ by itself, or the conflict would already occur in $Q$.

There is a direct comparison with the original deletion tops.
If $Y$ is a singleton, take $Q$ instead from **any** $H-S$
with $z\in S$, $|S|\le3$. The same conclusions apply for the
indicated choices of $S$, since $J-a-z=H-z$. Moreover $B-z$
is ambient-safe in $G$ in this case. It uses no erased pair,
and any old edge witnessed via $a$ was marked in $G$. Thus
$(B-z)+s$, $Q+s$ and $T_z+s,T_z+2,T_z+3$ are all ambient
maxima, with the same matching rule in $G$. For larger $Y$,
original deletion tops avoiding all changes are available this
way whenever $Y\subseteq S$ and $|S|\le3$. We do not assume
$B-z$ ambient-safe in that case. For all $Y$ the original
$H-S$ tops still compare with $T_z$ as in [§5](README.md#5-comparing-actual-maxima).

## 4. Two odd walks with realised steps

Here an odd walk may have the same starting and ending point.
Number its edges starting at one. We keep the following two
requirements distinct. A step may use just an edge of a link,
or it may need an edge occurring inside an actual safe trace.

**Theorem B.** With the same $J$ as in Theorem A, chosen with
all old erasures at $Y$ available, both statements hold.

1. There is an odd walk in $H[D]$ with both endpoints in $X$.
   Every odd-numbered edge is in an intrinsic $H$-top avoiding
   $Y$. These tops can all select $a$ in the respective modified
   graphs in the proof.
2. For **every** $z\in Y$ with $X_z\ne\varnothing$, there is
   an odd walk in $J[N_J(z)\setminus\{a\}]$ with endpoints in
   $X_z$ and all internal points in $O_z$. Its odd-numbered
   edges are inside old-label intrinsic $p$-sets of $J-z$
   (the site remains as a possible witness). In particular
   they are marked in $H-z$.

Each endpoint of the first walk has an actual $B_{zx}$ and a
$T_z$ as in Theorem A, and that same $z$ has the second walk.
In the second assertion the two endpoints may be different
from a particular prescribed $x$ of $X_z$.

### Proof of 1

Start with $N=X$ and erase from $J$ the spokes $an$ for $n\in N$.
Do this afresh for the current $N$ at each step. All $ay$ for
$y\in Y$ are bare now, since all their remaining witnesses were
in $X$. No old-label overrun is possible. Deleting spokes of $a$
cannot help a set omitting $a$. Hence the first order rule gives
an intrinsic $(p+1)$-set $T'+a$, with $T'$ avoiding $Y$.
No old pair within $T'$ was erased, and all its edges are
witnessed without $a$. Thus $T'$ is an intrinsic $H$-top.

Every dropped spoke was marked in $K$. This holds initially by
the contacts to $Y$ and at later steps by the link edge just used
to enlarge $N$. The set $T'+a$ cannot have been safe in $K$,
as it misses $Y$. Therefore some $u,w\in T'\cap D$ form an edge
in $H$ with $u\in N$. This edge is marked in $H$ by safety.

If $w\in N$ stop. Otherwise $aw$ needs a witness $r$ outside
$T'$, in $D\setminus N$ since no $ay$ is marked. Add $r$ to
$N$, recording $u,w,r$. The first edge is in $T'$, the second
is a link edge that witnesses $aw$. This step appends two
edges to an even walk from $X$ to $u$, giving an even walk
to $r$. Use trivial walks at initialization. The set $N$
strictly grows until the stopping case. Join the even walks to
the two final members across their stopping edge, reversing
the second walk. The resulting odd walk has the required
odd-numbered edges, including on the reversed part.

### Proof of 2

Fix $z$ and now start $N=X_z$. Erase from $J$ the edges $zn$
for $n\in N$, leaving the site row unchanged. There must be an
intrinsic $(p+1)$-set $B'$ omitting $a$. Otherwise we could
lower the minimized count in §2. Each erased edge was marked
in $J$, initially via $a$ and subsequently by a link edge.
Consequently $B'$ contains a triangle $zuw$ of $J$ with
$u\in N$. The set $B'-z$ is intrinsic in $J-z$. The selected
$z$ cannot witness any of its edges, and none of those edges
were erased. The edge $uw$ cannot use $a$ as witness either,
since $u,w$ cannot both be in $X_z$, an independent set.
This gives the extra mark in $H-z$.

If $w\in N$ stop. Otherwise $w$ is outside $R$, since all
$X_z$ were in $N$ from the beginning. The edge $zw$ needs a
witness $r$ outside $B'$ in the remaining old link. Such a
point must lie in $O_z\setminus N$, as $w$ misses $a$. Add it
to $N$, recording $u,w,r$ as before. The same increasing-set
argument yields the odd walk. No internal point lies in $X_z$,
since the construction never steps into $X_z$ except at a
stopping edge. This proves both assertions.

### Consequences of the parity obstruction

For each $z$ with a retained incidence, there must be a component
of the old link on $X_z\cup (N_J(z)\setminus(R\cup\{a\}))$
which is nonbipartite and meets $X_z$, or a bipartite component
in which $X_z$ meets both shores. A star at one external point
cannot suffice. The analogous alternatives hold for $X$ in
$H[D]$. Requiring the actual traces on odd steps is stronger
than these unweighted checks.

If $Z=\{z\}$, use $Y=Z$. Now $D=A$, $X$ is independent, and
the first walk lies entirely in **one** of $A_2,A_3$ by
anticompleteness. Both walks have length at least three. In
particular the configuration is excluded under **either** of
these sufficient conditions, expressed before choosing $J$.

* In each $H[A_i]$ every component meeting $X_z^0$ is bipartite
  with those contacts all in one shore per component.
* In $H[N_H(z)]$ every component meeting $X_z^0$ is bipartite
  with those contacts all in one shore per component.

If the first test fails on just one exclusive side, an endpoint
of the first walk and its $B_{zx}$ must use that side.

## 5. A simultaneous test on the original graphs

The preceding walks share a cut. There is also an exclusion by
testing both kinds of walk **simultaneously**, without finding
$J$. For a graph $F$ and a set $E$ of its edges, relate two
vertices, allowing equality, if they are joined by an odd
walk whose odd-numbered edges belong to $E$. Such a walk
is reversible with the same requirement.

On $X^0=\bigcup_{z\in Y}X_z^0$ put two relations as follows.

* **Red.** Use $F=H[D]$. Accept as $E$ only edges contained
  in an intrinsic $H$-top avoiding $Y$.
* **Blue.** Take the union over $z\in Y$ of the relations
  on $X_z^0$ using $F=H[N_H(z)]$ and $E$ the edges of $F$
  marked in $H-z$. For singleton $Y=\{z\}$, further restrict
  $E$ to edges contained in some old-label intrinsic $p$-set
  of $K-z$, with $a$ present as a possible witness.

**Theorem C.** No partition $X^0=U\sqcup V$ has $U$ free of
red pairs and $V$ free of blue pairs. A loop forbids the
corresponding choice at its one vertex. Thus even when both
walks of §4 exist separately, they have to preclude every such
partition. This is a two-literal clause test once the relations
are known. One may enlarge the relations, for instance by using
all link edges in each $E$, for a weaker sufficient exclusion.

**Propagation fact.** In $(F,E)$ prescribe minus at a set of
vertices. Propagate minus to plus across edges of $E$, and
plus to minus across all edges of $F$. There is no collision
if the prescribed set contains no related pair. In fact a
collision gives an even walk ending minus and an odd one ending
plus. Concatenate the odd walk and the reversed even walk to
obtain the forbidden pair. Conversely a forbidden walk propagates
plus to a prescribed minus. Unreached vertices stay blank.

**Construction.** Suppose the partition exists. Propagate in
the red graph from $U$ and erase the $a$-spokes at the resulting
minuses. For each $z\in Y$ propagate separately in its blue graph
from $V\cap X_z^0$ and erase $z$-spokes at those minuses. Distinct
blue centres are independent. Keep all $aY$ edges. They are
bare since every incident triangle $azx$ lost $ax$ or $zx$.
The output remains $K_4$-free. Every erased spoke was marked in
$K$, at a seed by $azx$, and otherwise by its propagation edge.
Every plus spoke becomes bare. Its possible triangles on the
relevant link are all broken by the second propagation rule,
and those using $aY$ were just handled.

A selected-site intrinsic $(p+1)$-set $T'+a$ avoids $Y$.
As before, $T'$ is an intrinsic $H$-top. A lost triangle inside
the set must have form $auw$ with $uw$ a red eligible edge.
A minus at one end forces a bare plus spoke at the other, which
excludes this set. Without such a loss the set would work in
$K$ while missing $Y$, also impossible.

Finally any intrinsic $(p+1)$-set $B'$ omitting $a$ must have
lost a triangle $zuw$, $z\in Y$. Its opposite edge $uw$ must
still be marked. At least one endpoint misses $a$, so $uw$
is marked in $H-z$. For singleton $Y$ the set $B'-z$ is
intrinsic in $K-z$ as required, since no other old centre
was edited, $z$ was selected, and restoring erased spokes of
the absent site cannot hurt. Thus $uw$ is eligible in the
blue graph at $z$. Again the negative spoke forces a bare
positive one within $B'$. This proves cap at most $p$ at
order $M(p)+1$, a contradiction.

### Choosing one blocker for each top

There is further freedom in C. Allow **any** independent
$Y\subseteq R$ meeting every member of $\mathcal T$, without
minimality. In the red graph choose just **one** edge per
intrinsic $H$-top $T'$ avoiding $Y$ and all isolates of $H[R]$.
Choose it inside $T'\cap D$. At least one exists since otherwise
$T'+a$ would be safe in $K$. Take $E$ to be the union of the
chosen edges. The proof still works. An original isolate cannot
lose its bare site contact. For any possible $T'+a$, its chosen
edge must lose a site spoke, so propagation still excludes it.

Now let $Z=\{z\}$ and take the specific three deletions
$Y=\{1,4,z\}$. They are independent by §1. Put
$D_2=A_2\setminus\{1\}$ and $D_3=A_3\setminus\{4\}$. Every
top in the preceding choice rule has an edge in **each** of
$D_2,D_3$. Indeed if it missed the edges of $D_i$, it could
take $i$ and $s$ in $G$. All bare contacts of $i$ in $H$ are
isolates, and $5$ in the third-vertex case is an isolate too.
Consequently we may use only one exclusive side for red, or
vary that side with the top.

In fact **some** intrinsic $H$-top avoiding $Y$ must avoid all
the isolates. Otherwise take $E$ empty for red and $U=X^0$,
contradicting C. The order rule itself gives an intrinsic top
on $H-Y$. The isolate-avoiding conclusion uses the fixed $H$
marks and does not assert that this particular top survives
recomputation on $H-Y$.

We can also run A and B on this triple. In A use any original
$T\in\mathcal T$ for each $T_y$, $y\in Y$, dropping the
condition $T_y\cap Y=\{y\}$, since now every such top contains
all three. The other conclusions of A and its proof are unchanged.
In B the **same** $J$ gives a first walk on each of $D_2,D_3$.
To see this, run proof 1 twice, starting at all of $X$ each time.
Every $T'$ produced there avoids the original isolates and the
triple, hence has an edge on the specified side. That edge must
meet $N$ or it would form a triangle at the site. Always use
such an edge. Its next link step stays on that side by
anticompleteness. This gives both walks, with all their endpoint
incidences critical in one $J$. For that graph the original
three-deletion comparison in §3 uses exactly $H-Y$.

For example, if $k_2=4$, the four exterior marked contacts
of $2$ induce a path with ends $W_{12}$ by
[the initial report, §3](README.md#3-paying-one-edge-and-coupling-two-tight-pairs).
Since $z$ misses $1$, name this path $r,z,u,w$ in order.
Then $H[D_2]$ has just one edge $uw$. Its other points beyond
the three surviving marked contacts have no neighbour there,
by bareness at $2$ or weakness of $25$. Both $zu$ and $1w$
must therefore be critical in the **same** $J$. Indeed the
walk must start and end at the two different ends of $uw$.
Only $z$ can supply $u$ and only $1$ can supply $w$ among the
three labels. This forces two instances of the crossing
witness, and every isolate-avoiding top above must contain
$uw$.

There is an extra restriction just from C. Choose $uw$ for every
top. The only possible red pair is then $u,w$, in either order.
Assign all points except $u$ to $U$, and then repeat with all
except $w$. Each singleton $V$ must have a blue loop. Since $u$
meets only $z$ in $Y$, and $w$ only $1$, the components of $u$
in $H[N_H(z)]$ and of $w$ in $H[N_H(1)]$ must **both** be
nonbipartite. The analogous conclusions use $4$ for $k_3=4$.

### An independent test by adding an edge

In the general class, choose $d,e=1,4$ or, when $Z=\{z\}$,
any two distinct members of $\{1,4,z\}$. They occur together
in every $T\in\mathcal T$ and are
nonadjacent by safety with $a$. Put $W=N_H(d)\cap N_H(e)$.
At least one of the following holds.

* $W$ meets $R$.
* $H[W]$ contains an edge.
* Some $w\in W$ has $dw$ or $ew$ bare in $G$.

Otherwise add $de$ to $K$. Its common neighbourhood
$W\cup\{a\}$ is independent, so this creates no $K_4$.
The spokes $ad,ae$ were already marked since a top with
the site selects both. No old $G$-bare pair in $H$ is
promoted. A safe set omitting the site is thus ambient-safe
and can take $s$. A safe set with the site cannot take both
$d,e$. If a promoted edge of $H$ was bare in $K$, it might
give a new site trace, but the trace is still ambient-safe,
and the two individual returns in §1 still work. Indeed their
bare contacts are still site isolates and all their original
link obstructions would still be triangles at the site.
Consequently such a trace of size $p$ still contains $1,4$
and meets $Z$. This gives a contradiction for $d,e=1,4$ and,
when $Z=\{z\}$, for each pair of $1,4,z$.

For $d,e=1,4$, anticompleteness gives $W\cap R\subseteq Z$.
In the singleton case $z$ misses both, so the first alternative
is impossible. In particular if $1,4$ have no bare contacts
in $P$, they need **two adjacent** common contacts outside $R$.

## 6. Exclusion at a small common neighbour

**Theorem D.** If $Z=\{z\}$ then $m(z)\ge7$. At $m(z)=7$
both $H[A_2]$ and $H[A_3]$ contain an odd cycle, in particular
$k_2,k_3\ge5$ in the notation of the initial report.

Use Theorem C with all seeds assigned to blue. There must be
an odd walk between points of $X_z^0$ in $H[N_H(z)]$. We
only need ordinary edges here. We can take all internal points
outside $R$ by keeping an odd segment between consecutive visits
to $X_z^0$. There are at least two distinct internal points,
since $X_z^0$ is independent and the walk has odd length.
They are marked neighbours of $z$ because they occur on link
edges. If there are just two such outside points available,
they are adjacent.

Recall the column removal proof in [§2](README.md#2-the-order-test-with-a-moving-deletion).
Remove $25$ first if present as a weak edge, then the star at
$s$. The remaining triangle incidence system allows no nonzero
partial signing splitting every touched triangle. Now $23$ occurs
only on $23z$, so remove this column and that triangle too.
Every such singleton removal preserves the obstruction by signing
the column backwards if needed. Isolated columns are impossible.
In particular each of $2z,3z$ still has a triangle. Thus each
$X_i=N_H(z)\cap A_i$ is nonempty. At $z$ the remaining link
has the original marked neighbours as vertices, with the link
edge $23$ removed. Each $i=2,3$ sees just $X_i$ there.

There are at least six marked neighbours, namely $2,3$, a
member of each $X_i$, and two internal points above. At six,
$2,3$ are leaves. The other four cannot contain an odd cycle
since the link is triangle-free. This bipartite link would give
a partial signing on the spokes at $z$, impossible.

Suppose there are seven. If both $X_i$ are singletons, peel
the two leaf spokes at $z$. If one $X_i$ has size two, the
other has size one and there are just two points left besides
$2,3,X_2,X_3$. These two are adjacent by the walk. Peel the
leaf spoke on the singleton side. Its sole link neighbour now
has at most one neighbour left, since $X_2\cup X_3$ is independent
and it cannot see both adjacent points. It must have one by
absence of isolated columns. Peel that spoke too.

In either case the link at $z$ now has five points and must be
a pentagon. Remove the remaining star at $z$, retaining all
columns off $z$. As for the star at $s$, a split assignment
lifts by alternating around the path obtained by dropping any
signed rim edge, or leaving the spokes blank if no rim edge is
signed. At $2,3$ the remaining links must each be nonbipartite,
since $12,34$ still supply columns. Their vertices lie in
$A_2,A_3$ respectively. Each such link has at most $k_i$
vertices, since it loses $z\in F_i$ and retains just one possible
marked rim neighbour besides its exterior points. This proves
the assertion.

For example if $k_2=4$, we therefore need $m(z)\ge8$.
At equality $X_2$ has the two points $r,u$ above. The blue loop
requires an odd cycle in $H[N_H(z)]$, hence at least three
marked neighbours outside $R$ there. Indeed vertices from the
independent $X_2\cup X_3$ occupy at most half of a cycle, and
its length is at least five. Together with $2,3$ and a member
of $X_3$ these exhaust all eight marked neighbours. Hence
$|X_3|=1$ and that odd cycle must be a pentagon. The same count
applies with $2,3$ interchanged. In particular if $k_2=k_3=4$
we need $m(z)\ge9$. These loop consequences use the
independence of $1,4,z$ as in §5.

## 7. Class checks and first open implication

In the distance-one minimization (including the smaller-cap
hypotheses in that class), **Theorem C for $Y=Z$ and Theorem D hold**
without any sign-agreement condition. For C use all of $Z$,
even if it is not minimal or $\mathcal T$ is empty. The proof
needs only that every member of $\mathcal T$ meets $Z$, which
follows directly from the returns. In the final construction
all $aZ$ are bare. Each new triangle at $a$ lies on one exclusive
side by anticompleteness. Copy the corresponding spokes of $2$
or $3$ after the old signing deletion, restricting the old signs
on surviving old triangles. No new spoke needs two different
signs. If the deletion was $2$ or $3$, delete $a$ instead.
If the old deletion is outside the new graph and the signing
already works, no deletion is needed. This proves class
preservation. The column arguments of D use only marked
minimality and erasures, which also preserve the class.

The extra edge test in §5 uses unrestricted induction, since
adding the chord can create new triangles. For the other
choices of $Y$, and for Theorems A and B, it
suffices in that minimization to check $K$ is in the class.
All subsequent graphs are obtained by erasure or restriction.
[Initial report §6](README.md#class-and-marking-checks) gives
a sufficient check. In particular the two simple bipartition
exclusions for singleton $Z$ follow even without that check
by using all-red or all-blue in C. The choice of one blocker
per top in C is valid for $Y=Z$ too. For the larger triple
$Y=\{1,4,z\}$, the partition test itself also works if the
triple is independent, since the final graph still has all $aZ$
bare. For the claims involving $J$ keep the class check above.

**Handoff.** Use §3 on the fixed old domain of $J$. The old
maxima $B_{zx}-x,B_{zx}-z$ and every three-deletion top there
have joint matching restrictions, including the one-refill
bound. Use both walks of §4 before forgetting the corresponding
witnesses. The simultaneous partition test of §5 can also use
the two mandatory labels $1$ and $4$ separately in the general
class. For a singleton common neighbourhood, the blue traces
and the new old-label maxima omitting $z$ can be compared with
the original deletion tops directly.

**Still open.** I cannot exclude a cut where the red and blue
requirements are incompatible and both realised walks exist.
In particular even for a singleton $Z$, the three-deletion
argument produces maxima separated from the common body $L$
by a multi-point exchange. It does not supply a second individual
refill of $L$. For several centres a further issue is that a
maximum in the fixed edited graph need not be safe in $G$.
Thus these proofs do not settle anticompleteness in general.

**Status.** Paper proofs only, with no search, solver assumption,
finite negative computation or kernel claim. The parent is
[the initial report](https://github.com/Drefetr/open-math-agents/commit/aef562e55ef5d176e6437488a6cba00c67319314).
The refreshed synthesis remains
`ef91ca1297a9101534ebece183f110f9645d2282`. This supplement
uses the same pinned readings. From the published two-commit
branch these checks should show one parent for the supplement,
a silent whitespace check, and only the two reports in the
assigned directory added relative to the synthesis.

~~~bash
base=ef91ca1297a9101534ebece183f110f9645d2282
test "$(git show -s --format=%P HEAD)" = aef562e55ef5d176e6437488a6cba00c67319314
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git diff "$base" HEAD
~~~
