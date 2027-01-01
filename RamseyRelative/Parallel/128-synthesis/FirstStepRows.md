# Distinct first steps inside one maximum

[ClassConcentration](ClassConcentration.md) gives many projected
endpoints inside one maximum, but they might all use the same
first step. Here a family of different rows forces a matching
**inside one maximum**, or gains a vertex at unchanged cap.
The number of rows comes from the size of the first class.
There is no lexicographic or mark hypothesis.

For example, if the first class has size $a\ge2$ and the
second class plus the joint deficit has size at least two,
$a(a-1)$ possible first steps can be tested at once for an
unmarked first class with disjoint links. If this covers the
first steps of all the proposed one-step bottlenecks, two
distinct steps are forced. There is a general covering formula
for any requested matching size. Section 5 separates a matching
in the full graph from one in a maximum, at arbitrary width.

## 1. A list of omissions

Let $G$ be four-clique-free of safe rank at most $c$. Safe
sets avoid original bare edges and triangles. Let $A,B$ be
nonempty groups of twins of sizes $a,b$ with independent
union. They need not be maximal classes. Write $L,R$ for
their open neighbourhoods and set
$$
 d=c-\max\{|T|: T\text{ safe},\ A\cup B\subseteq T\}.
$$
Use any projection $F$ of [ClassConcentration §3](ClassConcentration.md)
between separate left and right copies of $L,R$. In brief,
assign the ends of every bare edge and triangle in $L\cup R$
to shores containing them in every possible way. Also use
every edge there incident to a bare neighbour of a group with
that neighbour assigned to its own shore. Keep one cross
pair per assigned record. Extra physical cross edges are
allowed. For $X\subseteq L$ put
$$
 R(X)=\{v\in R:N_F(v)\subseteq X\},\qquad
 J(X)=(L-X)\cup R(X).
$$
The roles in $X$ and $R-R(X)$ cover $F$, so $J(X)$ is
safe and every retained bare neighbour of its own group
is isolated there. Indeed a violation gives a record with
a retained assignment and hence an uncovered cross pair.
A physical vertex can occur on both shores.

Take $a+1$ sets $X_j\subseteq L$. Use one site per set with
row $J(X_j)$. Alternatively a site may see only $L-X_j$.
When $d=0$ require one designated site seeing
$$
                       (L-X_j)\cup B,\qquad L\cap R\subseteq X_j.
$$
Here the points of $B$ are isolated in the row. The purpose
is to exclude $B$ when all sites occur. Call the indices
actually using $J(X_j)$ the tests.

For a nonempty index set $I$ form a family of subsets of $L$.
Use all bare neighbours of $A$ as singletons and all edges of
$G[L]$ as pairs, keeping only sets meeting every $X_j$ for
$j\in I$. Write $\tau_I$ for the minimum number of points
hitting all kept sets, zero for the empty family. Require
$$
                         \tau_I\le \max(0,a-|I|)                         \tag{1}
$$
for every nonempty $I$. This is an intersection payment as in
[IntersectionRows](IntersectionRows.md). The following rules
avoid checking all subfamilies.

* Sorted in descending order, omission sizes bounded termwise
  by $a-1,a-2,\ldots,0,0$ suffice. Use the smallest omission set
  among selected sites.
* If omissions are disjoint and $L$ independent, each size
  may be as large as $a-1$. Two or more selected sites leave no
  common blocker.
* For disjoint omissions with arbitrary links, for $a\ge2$, sizes
  at most $a-1$ suffice if at most one size is $a-1$. For two sites use
  the smaller set, and three sites leave no common blocker.

## 2. The simultaneous witness

**Theorem.** Either $L(c)\ge |G|+1$, or one original safe
$c$-set $T$ contains $A$, avoids $B$, and has the following
property for every test $j$. Every blocker of $B$ in $T$
meets
$$
                      R-R(X_j).                                  \tag{2}
$$
Here a blocker is a bare neighbour singleton or the pair of
other vertices in a triangle through a member of $B$.
The same $T$ serves the whole list. At maximum order the
witness is compulsory. This applies directly at the least
failure with order $L(C)$ and at smaller caps with order $M(c)$.

**Proof.** Delete $A$, retain $B$, and install the $a+1$
mutually nonadjacent sites. All rows are safe. Therefore there
is no four-clique and no original bare edge gains a tip.
A selected site excludes every isolate and every edge of
its row. In particular, for an output safe selection with
old part $S$ and nonempty site set $I$, every blocker of
$A$ in $S$ meets every $X_j$ for $j\in I$. This uses the
isolation property for the retained bare neighbours.
Dropping at most $\tau_I$ points permits restoring all of
$A$ in the original graph. For a proper nonempty
$I$ the selection therefore has size at most
$c-a+\tau_I+|I|\le c$. With no sites the original cap
applies. With all sites selected $S\cup A$ is
originally safe, of size $c$ in an excess. It misses $B$ by
the designated site or by $d>0$ (a maximum containing any
member of $B$ takes all twins). Each retained bare neighbour
of $B$ in a test is excluded and a retained link pair there
cannot occur. Thus (2) holds with $T=S\cup A$.

## 3. Turning the witness into disjoint paths

For an original maximum $T$ containing $A$ and missing
$B$, use a network with three layers:

* first steps in $L$,
* last steps in $R\cap T$,
* actual blockers of $B$ in $T$.

Use the edges of $F$ between the first two layers and
membership between the last two. Paths go from first to
last layer. Let $r(T)$ be the maximum number of paths with
no shared vertex in any layer. This asks even for distinct
blockers. The two roles of a common neighbour are separate.
With disjoint links this gives internally disjoint physical
three-edge paths from the first group to the second. Across
overlapping links one can retain at least a third with
physically disjoint interiors by greedy extraction.

Every transversal of the blockers inside $T$ has size at
least $b+d$: dropping it permits inserting $B$ in a selection
still containing $A$. Now consider any cut of this network,
written as first steps $U$, last steps $V$ and blockers
$\mathcal B$ that together hit all paths. For the witness
of §2,
$$
      U\subseteq X_j\text{ for some test }j
             \quad\Longrightarrow\quad |V|+|\mathcal B|\ge b+d.  \tag{3}
$$
Indeed any blocker outside $\mathcal B$ has by (2) a member
with a first neighbour outside $X_j$. This member must be
in $V$. Add one point from each remaining blocker to $V$
to obtain a transversal.

**Covering criterion.** Fix $1\le r\le b+d$. For each
candidate $T$ with $r(T)<r$, choose any cut of size below
$r$, which exists by vertex-capacitated Menger (add a source
and sink adjacent to the first and last layers). Retain
only its first part $U_T$. If the tests cover all these
sets by containment, then at maximum order some $T$ has
$r(T)\ge r$. Otherwise the construction would gain one
vertex, by (3). Thus one may direct the tests at the actual
shortages without covering every subset of $L$. When all
candidates are deficient, **every** choice of the cuts
must escape every affordable list.

For instance take disjoint links, $a\ge2$ and $r=2\le b+d$.
Use a full first row, including $B$ if needed. With $L$
independent the other $a$ tests can partition any $a(a-1)$
first steps into groups of size at most $a-1$. Therefore if
no eligible maximum supplies two paths, at least $a(a-1)+1$
distinct unavoidable first steps occur: more precisely,
any choice of one cut of size at most one per candidate
uses that many distinct first-step vertices. For a general
$L$ the analogous capacity is $a(a-2)+1$, by the third
rule in §1.

Here is a formula for arbitrary $r\ge2$. Suppose either
$d>0$ or the links are disjoint. Take integers $g\ge r-1$
and $s\ge1$ with
$$
                      \binom{g}{r-1}+(r-1)s\le a .                \tag{4}
$$
Divide any $gs$ first steps (or fewer) into $g$ parts of
size at most $s$. Use each union of $r-1$ parts as a test
omission. Fill unused sites with full first rows, including
the designated site if needed. With only tests chosen,
one omission pays by (4). Otherwise a full first row pays.
All sets of size below $r$ in the region are covered.
Consequently failure of the matching conclusion requires
more than $gs$ different first steps across every cut choice.
For fixed $r$ the capacity in (4) grows at least as a constant
times $a^{1+1/(r-1)}$, by taking $g$ a small constant times
$a^{1/(r-1)}$ and $s$ a small constant times $a$, rounded
down. Every link is safe, so $|L|\le c$. In particular
$gs\ge c$ forces the conclusion at every such cap.

## 4. Charging the right link

There is a smaller universe for every covering test above.
Write $k=r-1\ge1$, $m=b+d\ge r$. Give each first step $x$
the load
$$
       w(x)=|\{y\in R:x\in N_F(y),\ |N_F(y)|\le k\}|.
$$
Let $H$ consist of the first steps with load at least
$\lceil m/k\rceil$. **It suffices to cover all subsets of
$H$ of size at most $k$**, even if no test covers the first
part of an actual cut.

Indeed take the simultaneous witness and a cut of size at
most $k$. Write $u=|U|$ and use a test with $U\cap H\subseteq X_j$.
By (2) choose for each blocker outside $\mathcal B$ one
member with a first neighbour outside $X_j$. Unless this
member lies in $V$, *all* its first neighbours belong to
$U$, since otherwise a path escapes the cut. So it is
counted in the load of a point of $U-X_j$. Together with
$V$ and one member per exceptional blocker this gives
$$
        m-k+u\le m-|V|-|\mathcal B|
          \le \sum_{x\in U-X_j} w(x).                             \tag{5}
$$
For $u=0$ this is impossible. Otherwise the sum is strictly
below $um/k\le m-k+u$, again impossible.

Let $D$ denote any of the covering capacities above for the
chosen $r$ and link hypotheses. Thus at maximum order, if no
candidate has $r$ paths, then
$$
    (D+1)\lceil m/k\rceil
    \le\sum_{y\in R:\,|N_F(y)|\le k}|N_F(y)|
    \le k|R|\le kc.                                               \tag{6}
$$
In particular for two paths, independent $L$ and disjoint links,
at least $a(a-1)+1$ first steps must **each** have at least
$b+d$ private right neighbours. These private sets are disjoint.
Thus $(a(a-1)+1)(b+d)>c$ forces two paths in one maximum.
For comparable $a,b$ this reaches the cube-root scale in $c$.
More generally, for fixed $r$ and comparable $a,b$ the criterion
forces $r$ paths when $a$ exceeds a sufficiently large constant
times $c^{(r-1)/(2r-1)}$, under the hypotheses of (4).
This uses only the original cap on the right link.

## 5. A separation with many different bottlenecks

Take $a\ge3$, $h=a(a-1)$, $b\ge1$ and $b<q\le h$.
Use independent groups $A,B$ of sizes $a,b$ with links
$L=\{x_1,\ldots,x_h\}$ and $R$ consisting of $h$ groups
$R_j$ of $q$ points. Join $x_j$ to all of $R_j$.
Give each $x_j$ a pendant leaf. Match each $R_j$ to a
private set $V_j$ of $q$ points. Add independent selector
groups $P_j$ of size $q$, each complete to $V_j$ and to
all $R_k$ with $k\ne j$. There are no other edges.

This is triangle-free. The portion on $R,V,P$ has rank
$hq+q$. Without selectors the matching pays $hq$. Using
only group $P_j$ adds at most $q$, with equality requiring
all of $P_j,R_j$ and every other $V_k$. Using two or more
selector groups excludes all of $R$ and loses one entire
$V_j$ per used group, giving at most $hq$. If $B$ occurs
the bound is again $hq$ on that portion since $R$ is absent.
The pendant edges pay $h$ and all leaves can be taken with
$A$. Thus
$$
                    c=a+h+hq+q,\qquad d=q-b .
$$
Every maximum contains $A$ and selects exactly one $R_j$,
with all $h$ choices attained. The projection is a union
of $h$ stars, with matching number $h\ge b+d$. Yet in
each maximum its $q=b+d$ blocking endpoints have only
one first step. No single test omitting at most $a-1$
first steps excludes all these maxima: choose $j$ outside
its omission, so $R_j$ is absent from its row.

Use one full first row and $a$ tests partitioning $L$ into
sets of size $a-1$. Each maximum is caught by the test
omitting its $x_j$. Thus the entire installation has cap at
most $c$ and gains one vertex by §2. Here the private sets use exactly $h(b+d)$ right vertices,
just below the requirement in (6) for two paths. This is a below-order
control on one opening. It does not exclude other repairs.

[Checks](first_step_rows.py) compare physical installations,
cut sizes and the factored family. The unresolved case at
maximum order is a collection of maximum-specific shortages
too dispersed to be covered together. The proof does not
identify the maxima for different lists.
