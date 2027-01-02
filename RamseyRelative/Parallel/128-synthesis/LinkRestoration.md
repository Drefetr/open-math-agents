# Generating compatible restorations inside a link

[PooledJoins §5](PooledJoins.md) prices compatible repairs
but its conflict graph can be dense. Here is a different way
to generate the candidates. Start by paying for the closed
neighbourhood of a vertex. Give each neighbour its own test
for keeping that vertex. **All pairwise interference occurs
on edges of the original link.** Thus a triangle-free
conflict graph is automatic at every pivot. The gain has
to cover the excess of the initial bill.

Replacements can themselves be vertices of the deleted link.
No distance bound or colouring of their own links is needed.
The same theorem can drop multiple ranks in one graph.

## 1. The one-pivot formula

Use a four-clique-free $G$ of order $n=L(C)$ at the least
failing cap $C$. Safety excludes triangles and bare edges
(edges without a tip). Use $M(c)$ for the maximum triangle-free
order at independence number at most $c$, and put
$$
                        g(d)=n-M(C-d),\qquad 1\le d\le C.
$$
The installation works at arbitrary order with safe cap $C$.
Only the price uses smaller-cap comparison.

Fix any pivot $p$ and write $K=N_G(p)$. Pay a set $D$
containing $N_G[p]$, initially retaining $W=V(G)-D$.
Take a set of candidates $U\subseteq K$ to restore. Each
$x\in U$ has a fixed option:

* Leave $x$ unassigned, allowed only if $px$ was marked.
* Assign $x$ a replacement $q_x$ in $D-(U\cup\{p\})$
  anticomplete in $G$ to $U$.

Many vertices can use the same replacement. It may be
adjacent to $p$. Each candidate may also pay a set
$Y_x\subseteq W$. Write $W_x=W-Y_x$. Give $x$ a row
$R_x\subseteq W_x$ containing all original neighbours in
$W_x$ of $x$ and of its replacement if assigned. Allow the
candidate only when:

1. $R_x$ is safe in $G$.
2. The set $B_x$ of points of $W_x$ originally bare-adjacent
   to $x$ or its replacement consists of isolates of $G[R_x]$.

There is no search required for the row. Use the union of
the specified neighbourhoods. Any larger admissible row
restricts to this one. An unassigned option always passes
with its own neighbourhood and zero extra payment.

Form $F$ on $U$. For each $xy\in E(G[U])$ put $J=R_x\cap R_y$.
Declare $xy$ a conflict if any of the following holds.

* $J$ contains an edge.
* $J$ meets $B_x\cup B_y$.
* $J$ is nonempty and either $xy$ was originally bare or
  both $x,y$ are unassigned.

There are no conflicts on nonedges. The originally bare
case cannot occur inside $K$ but will matter in §3.

For every independent set $I$ of $F$ the following is a
necessary inequality:
$$
 \boxed{\quad |I|-\left|\bigcup_{x\in I}Y_x\right|
                              \le |D|-g(1).\quad}                 \tag{1}
$$
A strict reverse inequality gives a smaller-cap graph.
In particular with no extra payments the obstruction is
$\alpha(F)\le |D|-g(1)$. With $D=N[p]$ the price on the
right is exactly $1+\deg(p)-g(1)$.

## 2. Proof and the role of existing tips

Keep $W'=W-\bigcup_{x\in I}Y_x$ and restore $I$ with the
original edges inside $I$ and the contacts from $x$ to
$R_x\cap W'$. No old edge between retained vertices was
removed. A four-clique cannot have three restored points
since $G[K]$ is triangle-free. One restored point would
require a triangle in its row. Two would need an edge
in their common row. All cases are excluded.

An originally bare pair in $W'$ gains no tip by row safety.
Every contact from $x$ to $B_x\cap W'$ is bare, by isolation
inside its row and the second conflict test against restored
neighbours. The third test keeps edges between unassigned
points bare. Thus any output-safe set $S$ was safe in $G$.

If $S$ uses an assigned point $x$, return $q_x$.
Its originally bare neighbours in $W'$ conflict with $x$.
Any selected edge in its neighbourhood there would give
a triangle at $x$. The replacement has no neighbours in
$I$, so this exhausts its blockers. Otherwise return $p$.
Every selected neighbour of $p$ was unassigned and therefore
marked at $p$. No two of them are adjacent, by the third
test. This proves cap at most $C-1$ and (1) by order.

The proof uses only the points surviving together. In
particular a point paid by either endpoint is already
missing from the row intersection. Further payments can
remove additional tips. All tests above are sufficient,
without claiming that every failed test prevents repair.

## 3. Multiple returns with shared candidates

Take $d$ disjoint groups, each with a source $p_i$ and a
set of possible replacements. Require different groups to
be anticomplete in $G$, but allow edges within each group.
Put all groups and all $N_G[p_i]$ in $D$. Take $U$ in
the union of the source links outside the groups and
require $G[U]$ triangle-free. Every used replacement must
be anticomplete to $U$.

At $x$ assign one replacement from group $i$ or leave that
incidence unassigned, for each $i$ with $x\in N_G(p_i)$.
As before every bare incidence requires an assignment.
Use one row and one bare list including the requirements
of $x$ and **all** replacements assigned there. Use the
same conflicts, with the unassigned-pair test applied if
there is any source at which both ends are unassigned
neighbours.

The proof in §2 protects original bare edges inside $I$
as well, since there is no internal triangle and the third
test excludes exterior tips. In each group with a selected
assigned incidence use any one corresponding replacement.
In each other group use its source. All choices coexist
since different groups are anticomplete. Thus (1) holds
with $g(d)$ in place of $g(1)$, counting every restored
point and every payment only once. In particular the test
does not count a shared candidate once for each source.

## 4. Weighted surplus, with an automatic triangle-free graph

Use either version above. For any simultaneous independent-set
marginals bounded below by $\rho_x$ on $F$, and arbitrary
$0\le t_x\le\rho_x$, we obtain
$$
 \boxed{\quad
 \sum_{x\in U} t_x-
 \sum_{w\in W}\min\left(1,\sum_{x:w\in Y_x}t_x\right)
 \le |D|-g(d).\quad}                                             \tag{2}
$$
Thin the sampled independent set to the stated marginals
and take expectations in (1). The second term upper bounds
the expected physical bill. This applies to every restriction
of the options, including one chosen after seeing their costs.

Since $F\subseteq G[U]$ is triangle-free, the
[local Shearer bound, Theorem 1.2](https://arxiv.org/pdf/2501.00567)
of Martinsson and Steiner gives
$\rho_x=\kappa\log(2+\deg_F x)/(1+\deg_F x)$ with an absolute
positive constant, as in PooledJoins. Random local minima
alone give the elementary $1/(1+\deg_F x)$. One may always
give isolated candidates marginal one. Only the logarithmic
improvement uses the external theorem.

For zero payments one can price uncertainty about the options
before fixing them. Choose a distribution on valid assignments
with fixed $D,U$, possibly correlated. Put
$b_x=\sum_{y\in N_{G[U]}(x)}\Pr(xy\in F)$. Then
$$
                \sum_x\frac{1}{1+b_x}\le |D|-g(d).               \tag{3}
$$
Condition on the entire assignment before taking local
minima, then apply convexity. The logarithmic version with
$\kappa\log(2+b_x)/(1+b_x)$ follows the same way since
$\log(1+z)/z=\int_0^1(1+tz)^{-1}\,dt$ is convex for $z>0$.
Thus expected interference can be priced without claiming
independent realisability of different rows.

In particular for a fixed zero-cost menu at a single pivot
with $D=N[p]$, the number of isolated candidates plus the
independence number on the remainder cannot exceed
$1+\deg(p)-g(1)$. If that much is already supplied by
unassigned points, even one additional compatible restoration
pays. The still missing step is an upper bound on the local
costs or conflicts strong enough to force a violation.

## 5. Reusing a list of replacements

There is a stronger estimate when distinct options do not
interfere. Give each $x$ a list $L_x$ of legal zero-payment
options, possibly including the unassigned symbol. Assume
that for any adjacent $x,y$ every two differently named
options pass the pair tests. For each name $j$ let $F_j$
be the conflict graph for that single name on its eligible
vertices. Let $\rho_{xj}$ be simultaneous marginal lower
bounds for $F_j$ as above. Then
$$
        \sum_x\left(1-\prod_{j\in L_x}(1-\rho_{xj})\right)
                                  \le |D|-g(d).                  \tag{4}
$$
Independently sample one independent set per name. Keep
the union and give each covered point any one name that
selected it. Equal-name conflicts were excluded in that
sample and different names pass by hypothesis. This is
one physical output. With individual payments $Y_{xj}$
one can thin first to the exact marginals and subtract
$\sum_w\min(1,\sum_{x,j:w\in Y_{xj}}\rho_{xj})$ on the
left. Pay only for the names actually used.

In particular if every point has $l$ options of marginal
at least $\rho$, at most $|U|\exp(-l\rho)$ candidates
need be lost. This can be much smaller than the bill from
assigning names uniformly and only then resolving conflicts.

## 6. A shared exterior neighbour and an exact colouring test

Take any nonempty triangle-free graph $A$ with no isolates,
and $r\ge1$. Join a pivot $p$ to $A$ and to $r$ independent
points $q_j$ with no edges to $A$. A point $w$ sees all
of $A$, all $q_j$, a leaf $t$, and points $b_j$. Join
$q_j$ to $b_j$ and to its own leaf $z_j$. Use no further
edges. In particular $p,w$ are nonadjacent. The graph
is four-clique-free.

The cap is $C=|A|+1+2r$. Without $p$ use the bare edges
$wt,q_jz_j$ and count the $b_j$ separately. With $p$
the selected part of $A$ is independent, losing at least
one point. All of $A$, the leaf $t$, all $z_j$ and all
$b_j$ attain equality even intrinsically after deleting
$p$ and the $q_j$, since $w$ supports every edge of $A$.

Use $D=N[p]$, $U=V(A)$ and the unassigned option 0.
The row at 0 is $\{w\}$, and at $j>0$ it is
$\{w,b_j,z_j\}$ with bare list $\{z_j\}$. Every candidate
shares the exterior neighbour $w$ with every replacement.
Thus the separation test on the original rows fails for
every nonempty assignment, even after the pivots are removed.

Two adjacent points with distinct names have intersection
$\{w\}$ and pass. Equal positive names create a four-clique
on the two points and $w,b_j$. Equal zero names have the
exterior tip $w$ and fail the unassigned test. Thus the
maximum number kept by this certificate is **exactly** the
largest induced $(r+1)$-colourable order of $A$. Whenever
$\chi(A)\le r+1$, it gives a rank drop for $r+1$ lost
vertices, where deleting those very vertices alone did
not drop rank. This holds at unbounded chromatic number
by the shadow construction in [ReturnJoins](ReturnJoins.md).
For fixed $r$ the saving over an unassigned independent
set can also grow linearly, for instance on disjoint edges.
These graphs have leaves and do not meet extremal order.

## 7. An intrinsic test at every pivot

There is no need to supply a separate target pool. Write
$B$ for the bare neighbours of $p$ and $A=K-B$. Use
$D=N[p]$, $W=V(G)-D$. For each $q\in B$ form its list
of eligible $x\in K-\{q\}$ by testing the union of
$N_G(x)\cap W$ and $N_G(q)\cap W$ as in §1. Also give
every $x\in A$ option zero (unassigned). All these tests
use the same exterior. Every $q\in B$ is isolated in the
link, so reserving it as a replacement requires no other
candidate to be removed.

Keep any lists satisfying the distinct-name condition in §5.
One can always keep all options at bare vertices, since
they have no incident link edge. On $A$ one possible rule
is to keep all zero options and drop each nonzero option
that conflicts with any differently named option at a
neighbour. Other choices may be cheaper. For each retained
name use the graph $F_j$ on $A$ and the marginals in §5.
Put $\rho_{x0}=0$ when zero was dropped.

Reserve each $q\in B$ independently with probability $u_q$.
Then **for every pivot and every such choice**,
$$
\begin{aligned}
g(1)\le 1
&+\sum_{x\in B}\left[u_x+(1-u_x)
                \prod_{q\in L_x}(1-u_q)\right]\\
&+\sum_{x\in A}(1-\rho_{x0})
                \prod_{q\in L_x-\{0\}}(1-u_q\rho_{xq}).        \tag{5}
\end{aligned}
$$
Indeed every unreserved bare point with a reserved name
can be restored. Independently for each reserved name and
for zero use the selection in §5 on $A$. Restoring all
covered points leaves expected order loss at most the
displayed expression. A strict reverse inequality therefore
gives one cheaper opening. This proof counts even a name
used on both parts just once. Fixing the probabilities at
zero or one suffices for optimization by separate affinity.

For example take a common $u\in[0,1]$. If every bare point
has at least $s$ options and every marked point has
nonzero-name marginal sum at least $t$, the right side is
at most
$$
 1+|B|\big(u+(1-u)^{s+1}\big)
   + e^{-ut}\sum_{x\in A}(1-\rho_{x0}).
$$
So this pair of lower bounds on the menus cannot hold if
that quantity is below the Ramsey price. Empty $B$ and
sparse or highly conflicting menus remain possible.

[Checks](link_restoration.py) test actual conflicts,
simultaneous names, shared payments and the two-rank case.
The unresolved step is to force enough low-cost options
in a genuine maximum-order failure. Triangle-freeness of
the interference graph alone does not guarantee enough
available vertices.
