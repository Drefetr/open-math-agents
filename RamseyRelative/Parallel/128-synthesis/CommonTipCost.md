# How many returns can share one deletion?

The cone in [PriceRemainder §4](PriceRemainder.md) has arbitrarily
many base vertices which can each return after deleting one common
point and that vertex. At exact first-failure order this is impossible.
More generally, a common deletion of size $u$ can serve at most
$O(u)$ such vertices. The statement holds **simultaneously for
every common deletion** in the original graph. It allows all ways
of killing the last tip of an edge.

There is also a bound with arbitrary private costs. At any larger
drop $r$ with price $B_r$, only $O(B_r)$ vertices can have
individual universal bills costing a fixed fraction less than
$B_r/r$, even allowing a common preliminary deletion from the
saving. This version uses the cited weighted independence preprint.
The pure shared-deletion argument does not.

## 1. The interaction graph

Use one four-clique-free graph $G$ of order $n>M(C)$ at the least
failing safe cap $C$. Safety excludes triangles and bare edges,
meaning edges without a tip. Put
$$
 B_j=n-M(C-j),\quad 1\le j\le C,\qquad M(i)=R(3,i+1)-1 .
$$
A deletion leaving intrinsic safe rank at most $C-j$ costs at least
$B_j$. In particular $B_j\ge M(j)+1$ by disjoint union.

Fix $U$ of order $u$. Each member $v$ of $A\subseteq V(G)-U$
has its own bill $Y_v\subseteq V(G)-U$ containing $v$, of size
at most $q$, where $q\ge1$. Require that **every** intrinsic safe
selection in $G-(U\cup Y_v)$ can take $v$ back in $G$.
Equivalently all original bare neighbours of $v$ are paid and
every edge outside the payment with tip $v$ has all its tips in
$U\cup Y_v$. A singleton or a supported pair tests necessity.
No restriction is placed on overlap between different bills.

Use on $A$ the graph $D$ consisting of original bare edges
and edges with at least one tip outside $U$. In particular an
edge made bare by deleting $U$ is **omitted**. Then
$$
\begin{aligned}
 s\le\alpha(D)&\ \Longrightarrow\ B_s\le u+qs,\\
 s\le\deg_D(v)-|Y_v\cap N_D(v)|&\ \Longrightarrow\
                  B_s\le u+q(s+1) .                              \tag{1}
\end{aligned}
$$
These tests concern positive $s$. The available sets are always
safe in $G$, so their sizes are at most $C$.

For the first line take any $s$ independent vertices $J$ and
delete $U\cup\bigcup_{v\in J}Y_v$. Each member can return
individually since further induced deletions preserve safety
when vertices are restored. There are no original bare edges
in $J$ and every tip of an internal edge lies in $U$. Thus no
triangle with two or three members can block simultaneous return.

For the second line take $J\subseteq N_D(v)-Y_v$ of size $s$
and include $Y_v$ in the deletion as well. The full neighbourhood
of $v$ is safe in $G$. Every edge in $J$ has tip $v$, hence all
its tips lie in $U\cup Y_v$. This pays **all** two-member
conflicts with the one bill of the centre. In either case the
remainder has rank at most $C-s$.

In particular if $B_r>u+qr$ for some $r\ge2$, then
$$
              \alpha(D)\le r-1,\qquad \Delta(D)\le r+q-3 .          \tag{2}
$$
For $r=1$ the pool is empty. Even without an independence
estimate, maximal independent sets now give
$|A|\le(r-1)(r+q-2)$. A violating input gives a direct deletion
by (1), testing neighbourhoods first and then taking a maximal
independent set. No mark tie-break is required.

## 2. A common deletion with no private extras

Suppose $q=1$. There are no original bare edges incident to $A$
outside $U$. On every triangle in $D$, each opposite edge has
**exactly one** tip outside $U$, by the bill of the third vertex.
Consequently each neighbourhood in $D$ induces just a matching
and isolates. This is the two-page book exclusion.

Let
$$
       h=\max(\{0\}\cup\{1\le j\le C:B_j\le u+j+1\}).
$$
By (1) both $\alpha(D)$ and $\Delta(D)$ are at most $h$.
For $h=0$ the pool is empty. For arbitrary $z,t>0$ one has
$$
 |A|\le h\max\left\{\frac{(1+z)e^t}{z},
                       \frac{h(1+z)(1+2z)}{t}\right\}.             \tag{3}
$$
The known [book versus complete graph bound](https://doi.org/10.1006/jctb.1996.0055)
motivates using local sparsity. Here is a self-contained estimate
using the degree cap as well.

Sample an independent set $I$ of $D$ with probability proportional
to $z^{|I|}$. At a uniform vertex $v$ condition on $I$ off the
closed neighbourhood. Let $l$ be the number of neighbours left
available by that conditioning. The partition sum on these points
is at most $(1+z)^l$. Hence the conditional chance of taking $v$
is at least $z e^{-zl}/(1+z)$. The chance of omitting $v$ is at
least $1/(1+z)$. Given omission, the available graph is a matching
and isolates, so every available point has conditional probability
at least $z/(1+2z)$. Write $p=\mathbb E|I|/|A|$ for nonempty $A$.
Averaging and applying Jensen gives
$$
 p\ge z e^{-z\mathbb E l}/(1+z),\qquad
 hp\ge\mathbb E|N_D(v)\cap I|
       \ge z\mathbb E l/((1+z)(1+2z)).
$$
Split at $z\mathbb E l=t$ and use $p|A|\le h$ to get (3).

For growing $h$ choose $z=1/\log h$ and
$t=\log h-3\log\log h$. Then
$$
                |A|\le(1+o(1))h^2/\log h .
$$
As $u\ge M(h)-h$ for $h>0$, classical Ramsey growth already
gives $|A|=O(u)$, with $u=0$ excluded for nonempty $A$ by
$B_1\ge3$. Using the [Hefty–Horn–King–Pfender lower bound](https://arxiv.org/abs/2510.19718)
$M(h)\ge(1/2-o(1))h^2/\log h$ gives the explicit consequence
$$
                         \boxed{|A|\le(2+o(1))u}                   \tag{4}
$$
as $u$ grows. Bounded $h$ causes no issue since $|A|\le h(h+1)$.
No asymptotic input is needed for (1)–(3).

## 3. Arbitrary private bills

The graph $D$ is still four-clique-free. Therefore under (2),
[Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
gives
$$
        |A|=O\left(\frac{r(r+q)}{\log(r+q+2)}\right).              \tag{5}
$$
In particular take $u\le\epsilon B_r/2$ and
$q\le(1-\epsilon)B_r/r$ for fixed $0<\epsilon<1$. Then
$|A|=O(B_r)$ since $B_r\ge M(r)+1$. This conclusion concerns
all cheap vertices, even when each pays for different alternative
tips. For $q\ge r$ the bound is $O(B_r/\log(r+2))$.
When prices vary, one can apply (1) on every sublevel set,
or use the actual union sizes in its proof.

An unconditional interpolation is available when private bills
rarely include other pivots. If $|Y_v\cap A|\le a$ throughout,
put an edge between two pivots whenever either lists the other
in its bill. Every induced subgraph has average degree at most
$2(a-1)$. Colour greedily in reverse minimum-degree order with
$2a-1$ colours. On any colour class a triangle of $D$ can have
no second tip **in the class** on any of its edges. The proof
of (3) applies there with $h=r-1$ by (1), since no centre pays
another point in the class. This gives $O(a r^2/\log(r+2))$
without the preprint or any bound on the private costs outside
the class other than the price condition in (2).

## 4. Two actual obstructions per vertex, simultaneously

Here is a consequence that does not require the Davies input.
For every vertex $v$ use the following records of resources,
always excluding $v$ itself.

* A singleton $x$ for an original bare edge $vx$.
* A triple $\{x,y,w\}$ for triangles $vxy$ and $wxy$ with
  $w\ne v$. These four points form an induced diamond since
  a four-clique is forbidden. The label $v$ is a tip.

**Theorem.** Every vertex of one first failure can be given two
records, disjoint from one another at that vertex, so that each
physical point occurs as a resource at most an absolute constant
number of times across the entire assignment. There is no
independence, safety or size restriction on the set of labels.
The records need not lie in one maximum selection.

First allow each vertex $v$ an arbitrary private veto $L_v$ of
at most three other points. Use only records missing this veto.
For any common set $U$ let $X$ be the labels with no remaining
record disjoint from $U$. Then for an absolute $K$,
$$
                         |X|\le K |U| .                            \tag{6}
$$
Indeed for $v\in X-U$ the lack of a record is exactly the
universal bill condition with $Y_v=(L_v\cup\{v\})-U$.
When $u=0$ this is impossible by $B_1\ge5$, using the
[positive-cap merge](RainbowContacts.md#1-paying-for-every-subpool)
at the inherited first-failure range. For $u\ge1$ take
$h$ maximal with $B_h\le u+4(h+1)$, or zero if none qualifies.
Both independence and maximum degree on each of the at most
seven colour classes of §3 are at most $h$ by (1). By (3) their
total order is $O(h^2/\log(h+2))=O(u)$ for growing $h$, since
$M(h)+1\le u+4(h+1)$ and $M(h)=\Omega(h^2/\log(h+2))$.
Bounded $h$ also gives $O(u)$. Include the at most $u$ labels
inside $U$. This proves (6) uniformly over the private vetoes.

Give the resources arbitrary nonnegative weights $w_x$. The
minimum weight of an allowed record at $v$ is at most $3b_v$,
where $b_v$ is the smallest possible maximum weight in such
a record. By (6) with $U=\{x:w_x>t\}$ at each $t\ge0$,
$$
 \sum_v\min_{Q\ {\rm allowed\ at}\ v}\sum_{x\in Q}w_x
                \le3\int_0^\infty |\{v:b_v>t\}|\,dt
                \le3K\sum_x w_x .
$$
Thus a fractional choice of one record per label exists with
all resource loads at most $3K$. Indeed otherwise the convex
hull of integral load vectors plus the nonnegative orthant
would strictly separate from the constant vector $3K$ by a
nonnegative weighting, contradicting the inequality.

For clarity, round this fractional choice by keeping the label
sums and the current resource sums as equalities. Fix integral
coordinates permanently. Drop any resource equality with at most
six fractional entries. If $f>0$ entries are still fractional
and every remaining resource touches at least seven of them,
there are at most $f/2$ nontrivial label rows and $3f/7$
nontrivial resource rows. Each nonintegral label has at least
two entries since its sum is integral. The total is less than
$f$, so move along a nonzero null direction to a box endpoint.
Repeat. Each dropped resource gains at most six units after
its row was dropped. This yields integral load at most $3K+6$.

Apply this once with empty vetoes and again with the entire
first record vetoed privately at each label. Total load is at
most $6K+12$. In particular, among **any** $m$ labels we can
retain $\Omega(m)$ with their complete two-record configurations
vertex-disjoint across labels. Greedily choose one and remove
all meeting it, at most $7(6K+13)$ labels including itself.
If those labels have no original bare neighbours this gives
linearly many disjoint pairs of diamonds sharing just their
prescribed tip within each pair. This conclusion concerns the
specified labels, with no claim that most labels lack bare edges.

## 5. What this excludes in the price remainder

Use $U=Z$ from [PriceRemainder](PriceRemainder.md). If $|Z|=o(n)$,
then all but $o(n)$ vertices outside it still have an original
bare neighbour or a full diamond record avoiding $Z$. In fact
the two assigned records in §4 both survive for all but $O(|Z|)$
labels, simultaneously for every $Z$ with the same assignment.
For each such surviving label the records obstruct returning it
at the unit bill outside $Z$, even with all lost supports paid.

In particular one shared apex cannot make even one singleton
returnable at total cost two at exact order. The cone example,
where arbitrarily many vertices rely on one apex, violates this
condition. For large common deletions the quantitative bounds above
still apply. They leave open concentration of the essential lost
edges at vertices which **also** possess these surviving records.
Finding disjoint records alone does not show they can be cleared
profitably. The unrestricted comparison remains open.

[Checks](common_tip_cost.py) exercise the neighbourhood return,
tip accounting, finite occupancy bound and simultaneous rounding.
