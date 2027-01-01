# One contact table for a whole Ramsey template

[RandomIntersections](RandomIntersections.md) used independent
sites and small crossing components. Here the crossing graph can
be arbitrary. Pay once for a cover, then put edges between new
sites. The contact tests can vary from site to site even within
one connected template. We obtain an order gain or a lower
bound on the number of different **actual** traces at some
deficit. The estimate depends on the size of the cover, with
no maximum block size condition.

There is also a limitation. For independent contacts, one elementary
monotonicity condition characterizes all feasible rank tables up
to an additive constant. We use this to separate the construction
from both direct deletion and the disjoint-row threshold formula
on the same contact set by an unbounded factor.

## 1. Exact optimization with independent contacts

Let $H$ be four-clique-free, let $s$ denote intrinsic safe rank
(avoiding bare edges and triangles), and fix an independent
contact set $D$. At target cap $c\ge s(H)$ put
$$
 d(S)=c-\max\{|T|:T\text{ safe in }H,\ T\cap D=S\},
                    \qquad S\subseteq D.
$$
Every trace is feasible. Attach a triangle-free graph $Q$ of
sites. Each $v\in D$ contacts an independent set $J_v$ of sites.
There are no other new edges. This creates no new triangles.
Write $N(S)=\bigcup_{v\in S}J_v$. The exact order recoverable
within this rule is
$$
 \max_{Q,(J_v)}\{|Q|:\ \alpha(Q-N(S))\le d(S)
                           \text{ for all }S\subseteq D\}.          \tag{1}
$$
Indeed for each trace the largest site contribution is precisely
the left side. The empty trace bounds the search by $M(d(\varnothing))$,
where $M(b)$ is maximum triangle-free order at independence at
most $b$. This is the trace version of the matching calculation
in [RowRank](RowRank.md). The sites are installed once.

For example take $p=d(\varnothing)$, $q\le p$ disjoint edges
and $p-q$ isolated sites. Give every contact all isolates and
one endpoint per edge according to its $q$ bits. Then the
$p+q$ points fit precisely when every nonempty trace $S$
is constant on at most $d(S)$ coordinates. Complementary rows
can be used repeatedly even if no collection of disjoint rows
works at the corresponding higher depths.

## 2. Sampling with arbitrary crossing components

Here the contacts need only be **safe**. Use a graph $G$ at
cap $c$, of order $L(c)-k$, where $L(c)$ is the maximum
four-clique-free order at that cap. Below the least failing
cap this equals $M(c)$. Choose nonadjacent pivots $o,x$.
Delete $Y$ containing all common neighbours, off the pivots,
and put $D=(N(o)\cup N(x))-Y$. Require $D$ safe in $G$ and
each remaining bare neighbour of either pivot isolated in
$G[D]$. A cover of all crossing edges after the common-neighbour
deletion suffices. Assume all original safe selections through
both pivots avoiding $Y$ have size at most $c-h$.

Add $ox$ and take a disjoint union $Q$ of $l$ copies of a
triangle-free graph of independence at most $b\ge1$, e.g.
of order $M(b)$. Write $a=lb$ and $m=|Q|$. Suppose
$$
                  a\le h+1,\qquad m>k+|Y|.                       \tag{2}
$$
Consider originally safe $T$ outside $Y$ missing at least one
pivot, with deficit $d=c-|T|<a$. For the missing pivots collect
all their blockers in $T$, the bare neighbour singletons and
pairs completing a triangle. For each different blocker family
at each deficit choose a maximal disjoint subfamily by a fixed
rule. Deduplicate these subfamilies at each deficit to get
$\mathcal P_d$. A record $P$ has $u(P)$ singletons and $v(P)$
pairs. Then
$$
 \boxed{\quad
 1\le\sum_{d=0}^{a-1} i_{d+1}(Q)
    \sum_{P\in\mathcal P_d}
    \exp\!\left[-(d+1)
           \left(\frac{u(P)}{8b}+\frac{v(P)}{32b^2}\right)\right]
 \quad}                                                           \tag{3}
$$
where $i_j$ counts independent $j$-sets. Also
$$
                       u(P)+2v(P)\ge h+1-d.                       \tag{4}
$$

**Proof.** Delete the vertices in the record from $T$ and
restore all missing pivots. Maximality of the packing ensures
all blockers are hit. Restoring at least one vertex proves (4).

Independently for each point of $D$ mark each site with
probability $1/(2b)$ and retain marks having no marked neighbour
in $Q$. Use the retained set as its site neighbours. Each site
row is safe in $G$ and adjacent sites have disjoint rows.
No four-clique is created. Old edges receiving new tips were
marked in $G$, and $ox$ is bare. Every output selection projects
to an originally safe old part. No assertion of intrinsic safety
after the deletion alone is needed.

For a fixed independent site set $I$, an actual singleton
blocks a site if it contacts that site. A pair blocks it if
both points contact it. This gives respectively a bare edge
by isolation or a triangle. In one copy let $j$ sites of $I$
occur. Every degree is at most $b$ by triangle-freeness. For
one point the retention probability at a given site is at least
$1/(4b)$ by the union bound on neighbours conditional on marking.
For a pair the probability of both retentions is at least
$1/(16b^2)$. For two distinct sites the probabilities of these
events occurring at both are at most $(2b)^{-2}$ and $(2b)^{-4}$
respectively, just by the marks required. Subtracting pair
intersections from the sum of individual probabilities and
using $j\le b$ gives hit probabilities at least $j/(8b)$ and
$j/(32b^2)$ respectively. Multiply miss bounds across copies
and across the disjoint records within $P$.

An excess must use some $d+1$ independent sites with no hit
from the corresponding $P$. One event covers every selection
giving that record. The union bound gives (3), since a strict
reverse inequality constructs an output of order greater than
$L(c)$ at cap $c$. This uses no independence between records
of different selections.

**Quantitative form.** Put $\lambda=1/(8b)$ for unmarked
pivots and $1/(64b^2)$ in general. For some $0\le d<a$,
$$
 \log|\mathcal P_d|
 \ge (d+1)\big(\lambda(h+1-d)-\log(em/(d+1))\big)-\log a.          \tag{5}
$$
Use (4), the largest summand by deficit and the binomial
bound on $i_{d+1}$. For instance if $a\le(h+1)/2$ and
$\lambda(h+1)\ge 8\log(em)$ with $m\ge a$, this forces
$\log|\mathcal P_d|\ge (d+1)\lambda(h+1)/4$.
One can take $l=\lfloor(h+1)/(2b)\rfloor$ and, for large $h$,
$b$ a sufficiently small constant times $h/\log h$ in the
unmarked case or $\sqrt{h/\log h}$ generally, rounded down.
Indeed $M(b)\le b(b+1)$ by greedy colouring. With the
[Ramsey growth estimate used in RankLoss](RankLoss.md),
the two template orders are respectively of order
$h^2/\log^2 h$ and $h^{3/2}/\log^{3/2} h$. The trace bound
applies if the bill in (2) fits. These scales refer to
recoverable order **conditional on** the trace test.

## 3. What a contact table alone can say

A function $d:2^D\to\mathbb Z_{\ge0}$ is realizable as in
§1 for some triangle-free host and some cap $c$ if and only if
$$
                  d(S)+|S|\le d(T)+|T|\quad(S\subseteq T).        \tag{6}
$$
If the cap is to be attained, also require $\min d=0$.
Necessity follows by removing contacts. For sufficiency take
$C$ at least the largest $d(S)+|S|$. The integer
$f(S)=C-d(S)-|S|$ is decreasing under inclusion.

For each $j=1,\ldots,f(\varnothing)$ make a candidate per
maximal member $A$ of $\{S:f(S)\ge j\}$. Join that candidate to
$D-A$. Use the [binary-tree switches](ExteriorGuards.md) on
these candidates separately at each level. Specifically put
the candidates at leaves of a full binary tree and add a
disjoint edge at each internal node. Its two ends see all
candidates in the respective children. No tree edges themselves
are used. This is triangle-free. With $r>0$ selected candidates,
exactly $r-1$ internal nodes lose both switch options, by
contracting unary nodes in the subtree spanning the selected
leaves from the root. Thus a level contributes its internal
node count plus one precisely when some candidate can be used,
equivalently $f(S)\ge j$. For one candidate no switches are
needed. With $B$ internal nodes in total the conditional
maximum is $|S|+B+f(S)$, giving the table at $c=C+B$.

For a proposed installation in (1), the pointwise **least**
realizable deficit table supporting it has the formula
$$
 d_Q(S)=\max_{I\text{ independent in }Q}
                  \big(|I|-|S\cap N_D(I)|\big),                  \tag{7}
$$
where $N_D(I)=\{v:J_v\cap I\ne\varnothing\}$.
Indeed any feasible table must pay $|I|$ after removing those
contacts, so (6) gives the lower bound. Conversely (7) satisfies
(6) and pays for any available independent set by taking that
set as $I$. The empty set gives nonnegativity. In particular
$d_Q(\varnothing)=\alpha(Q)$.

This construction may cost very large order and cap. It gives
no claim of realizability at Ramsey order.

## 4. An unbounded separation on one contact set

Use $b$ tending to infinity and take $Q$ to be $b^2$ disjoint
triangle-free extremizers of order $M(b)$ at independence $b$.
Put $p=b^3$, $m=b^2M(b)$ and $K=16b$, with $K<p$.
Use the retention distribution of §2. All probabilities are
rational, so take a finite multiset $D$ of contact types with
exactly those frequencies (one type is an independent set
$J_v$), repeating it until $|D|> 8p+2M(p)$. This is an
existence construction and requires no enumeration in the proof.
Realize (7) by §3. The cap $c$ is attained since $d_Q(D)=0$.
In fact every nonempty independent $I$ has more than $p$ contact
neighbours by repetition, which we impose as well.

For every $I$ of size at least $K$ the proportion of points
missing it is at most $\exp(-K/(8b))<1/4$ by §2. Consequently
every $S$ with $|S|\ge |D|/2$ satisfies
$$
                              d_Q(S)<K .                          \tag{8}
$$
Indeed such an $I$ hits more than $|D|/4>p$ points of $S$,
and smaller sets contribute less than $K$ to (7).

Compare three recoveries on this **same** exterior and $D$.

* Installing the prescribed template gives $m$ additional
  points at cap $c$, by (1) and (7).
* Delete any subset of $D$ and use the actual rank drop $r$
  to install a disjoint triangle-free graph of cap $r$.
  The drop is at most $p$ by the empty trace. If at least
  half the contacts are deleted the net gain is negative.
  Otherwise (8) on the survivors gives $r<K$, so the net
  gain is at most $M(K-1)$.
* In [LayeredRecovery §1](LayeredRecovery.md) allow arbitrary
  disjoint rows within $D$ at each threshold, freely reusing
  contacts between thresholds. A successful row at depth
  $t$ must meet every selection of deficit less than $t$.
  For $t\ge K$ it therefore has more than half the contacts
  by (8) on its complement. Only one such row fits and above
  $p$ none fits. Levels ending below $K$ together give at
  most $M(K-1)$ points by disjoint union of their templates.
  Levels ending at or above $K$ have independent templates
  and contribute at most $p$ more.

Thus the two other bounds are at most $p+O(b^2)$ whereas
$m/p=M(b)/b$ tends to infinity. If desired this divergence
alone follows without sharp Ramsey estimates. On
$\lfloor b^{5/4}\rfloor$ vertices keep edges independently
with probability $b^{-7/8}$. Expected triangles are
$O(b^{9/8})$ and expected independent $b$-sets are at most
$\exp(O(b\log b)-\Omega(b^{9/8}))$. Some outcome permits
deleting one vertex per triangle with at least half the
vertices left and no independent $b$-set.

To give the comparison a common opening, adjoin $p$ independent
vertices seeing all of $D$. Using any of them forces the empty
trace which pays for all $p$, so the input still has rank $c$.
Removing them and installing $Q$ gains $m-p$ at this cap.
This comparison does not optimize changes outside the named
contact set. In particular the realization has many cheap
vertices and is below failure order. The unrestricted step
still missing is to force a sufficiently economical cover
and sufficiently few obstructing traces in a single extremizer,
or exploit the order cost of realizing a resistant table.

[Checks](contact_tables.py) build small hosts from their tables,
verify the site formula and check both singleton and pair
sampling estimates. The separation uses symbolic families.
