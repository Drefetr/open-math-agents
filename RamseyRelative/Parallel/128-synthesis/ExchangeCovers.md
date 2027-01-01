# Paying for a cover of conditional optima

Here is a smaller-cap conversion that allows the optimal selections
to change completely at every step. It uses no fractional rounding.
The input can be a cover by families satisfying basis exchange, but
only **one direction at one block per family** is needed. A second
test works even with exceptions scattered across every member of
every family.

The converse at a least failure concerns exact optima through a
prescribed seed in one residual domain. Every minimum-transversal
chain has many such domains at the scales in Section 5. One can
force a single
optimum with many points that are individually expensive on
**all** the prescribed comparison sets. One can simultaneously
prevent any direct replacement on specified blocks of those sets.
The seed can be a packet seed. The proof gives no reason yet for
the needed cover to exist at every step.

## 1. The deletion account

In a four-clique-free graph $G$ of order $n$ and safe rank $C$,
freeze all bare edges and triangles in $G$. Let $M(j)$ be maximum
triangle-free order with independence number at most $j$, and
$\Delta_d=M(C)-M(C-d)$. Choose a safe seed $P$, possibly empty.
Let $U_0$ consist of points $v$ outside $P$ with $P+v$ safe.
On $U\subseteq U_0$ use the family
$$
               \mathcal F(U)=\{S\subseteq U:P\cup S\text{ safe}\}.
$$
Let $a(U)$ be its maximum size and call attaining sets bases.
This terminology asserts no exchange axiom. Select a final
clearing $F$ including $P$ and $V(G)-U_0$ so every forbidden
clique meeting $P$ meets $F-P$. The closed neighbourhood of $P$
works. In the empty case take $F=\varnothing$.

Fix integers $|P|\le d\le C$, $d>0$, and $w\ge0$ with
$$
                 |F|+w(d-|P|)<\Delta_d.                         \tag{1}
$$
Start at $U_0$. While $a(U)>C-d$, delete from $U$ a set of at
most $w$ points hitting all its bases, whenever possible.
Any such deletion reduces $a$ by at least one. After at most
$d-|P|$ successful steps the induced graph on $U-F$ has intrinsic
rank at most $C-d$. Indeed every intrinsically safe set there
remains safe in $G$ and can take $P$ back. The actual loss of order
is the size of the **union** of $F$ and all step deletions, strictly
below $\Delta_d$. This is a funded smaller-cap reduction.

At a least failing cap with $n>M(C)$ this is impossible by smaller-cap
comparison. Thus there is a single domain $U$ with $a=a(U)>C-d$
in which **every** deletion of at most $w$ points leaves an original
basis intact. No rank comparison between independently optimized
graphs is used. All remaining assertions concern this same $U$.
The stopping argument is a specialization of the principle in
[ExchangePlateau](ExchangePlateau.md). The new issue is which covers
can actually be paid for.

## 2. Paying for a direction of exchange

For a basis $B$ and a nonempty block $D\subseteq B$ put
$$
 L(B,D)=\{v\in U-(B-D):(B-D)+v\in\mathcal F(U)\}.
$$
Every independent subset of this list can join $B-D$ together.
Its size is at most $s=|D|$. Thus
$$
           D\subseteq L(B,D),\qquad
           |L(B,D)|\le {s+3\choose3}-1 .                         \tag{2}
$$
This is the elementary two-colour Ramsey recursion for a four-clique
or an independent $(s+1)$-set. For one point the list is a clique
of size at most three.

A family of bases is covered by this direction if each member
meets the list. In particular this holds for a family containing
$B$ that satisfies ordinary matroid basis exchange. Fix $t\in B$,
take $D=\{t\}$, and apply exchange from $B$ towards each member
missing $t$. One may even choose $B$ outside the family and merely
ask for a single possible entrant from each member missing the block.

Consequently a cover by $k$ matroid families costs at most $3k$
at a step. More generally charge the union of the lists in (2).
If it costs at most $w$, it cannot cover the stopped domain.
There is **one** basis $T$ missing every specified block and
such that for each test $(B,D)$, every point of $T-B$ is still
blocked after **all** of $D$ is removed from $B$. Choosing a
different incoming point for each direction cannot help.

## 3. Covers allowing exceptional entrants

Let $L\subseteq U$ be any set and $r\ge1$ an integer. Consider
the family of all bases with fewer than $r$ points outside $L$.
There is a single deletion hitting this family of cost at most
$$
     H(L,r)=\left\lfloor
         \frac{r(C+1)|L|}{|U|-(r-1)(C+1)}\right\rfloor            \tag{3}
$$
when the denominator is positive. In particular one need not hit
an entire family with the same exchange direction.

Choose $r$ independent queries $Q$ in $U$, successively minimizing
$|N_G[y]\cap L|$ among points outside earlier closed neighbourhoods.
Every degree is at most $C$ by neighbourhood safety, and the sum
of the costs over all possible points is at most $(C+1)|L|$.
Delete just $N_G[Q]\cap L$, which gives (3). For **every** basis
$T$ and $Q'\subseteq Q$, replacing $N_G[Q']\cap T$ by $Q'$ is
feasible through $P$. The queries are independent and individually
allowed through $P$. Hence
$$
                      |N_G[Q']\cap T|\ge |Q'|.
$$
Hall matches the queries to distinct points of $T$ by equality or
adjacency. For any surviving basis all matched points lie outside
$L$. This proves the claim. One can combine several tests of (3)
and Section 2 before testing the actual union cost against $w$.

For an application take any bases $B_i$ and positive integers $t_i$.
Put in $L$ every $B_i$ and every point outside $B_i$ which can join
it through $P$ after omitting at most $t_i$ points of $B_i$, for
at least one $i$. We have
$$
          |L|\le\sum_i (C+2048t_i^2 C^{2-1/t_i}).                 \tag{4}
$$
This uses the zero-deficit proof of [OmissionRecords §1](OmissionRecords.md)
with cap parameter $C$. To check the conditional use, fix a request
of at most $t_i$ deletions per entrant, removing non-neighbours from
its request. Users at one point still induce a triangle-free graph.
An independent sample of surviving users can accompany $P$ and the
undeleted part of $B_i$, so its size is at most the number omitted
by **optimality through $P$ on $U$**. These are the two feasibility
inputs in that sampling proof. In its notation $s=(16t_i)^2$,
$p_0=2sC^{-1/t_i}$, the expected surviving sample after edge removal
is at least $N/(3C)$ for $N$ candidates while expected deletions
are at most $Cp_0+N/(16C)$. Rearrangement gives (4).
For $p_0\ge1$ use $|U|\le C(C+1)$ by greedy colouring.
For $t_i=1$ one can simply use $3C$ for that entire summand by (2).

At the stopped domain, whenever (3) is affordable there is a basis
with at least $r$ distinct entrants **each** needing more than $t_i$
omissions on **each** $B_i$. In fact they are matched to the queries.
Every such cost is witnessed by genuine forbidden cliques. For one
entrant the blockers projected onto $B_i$ have size one or two,
so more than $t_i/2$ disjoint blockers exist there. Disjointness
across entrants is not asserted. This test and (2) can use the same
basis by reserving their combined budget.

## 4. Paying cumulatively across ranks

One can keep going through a failed budget test. At each positive
rank above $C-d$ take a minimum-cardinality transversal $Z_i$ of
the current bases, with **any** tie choices. For $z\in Z_i$ some
basis $T_z$ meets $Z_i$ just in $z$, by minimality. Deleting $Z_i$
therefore drops the rank by exactly one. In particular
$T_z-\{z\}$ is a basis at the next rank in the same chain.
At most three different $z$ can give the same residual basis.
Any two such points must be adjacent or both could be restored
to that basis, contradicting the old rank. Thus at least
$\lceil |Z_i|/3\rceil$ distinct next bases are obtained without
any new optimization. Even the choices of the private witnesses
are arbitrary.

This also gives a test using extensions of the next family.
Put $b_i$ equal to the number of distinct next bases admitting
even one extension back by a point of $Z_i$. Then $|Z_i|\le3b_i$.
The chain gives a concrete reduction whenever
$$
       |F|+\sum_i \min\{3b_i,\text{cost of any covering tests at }i\}
                   <\Delta_d .                                    \tag{5}
$$
Missing covering tests have cost infinity. Indeed these are upper
bounds on the actual step costs and the same final clearing works.
One may further subtract the actual overlap with $F$. No step needs
to pay its own individual Ramsey jump.

Conversely at a least failure there are at most $d-|P|$ steps and
$$
  \Delta_d+1\le n-M(C-d)\le |F|+\sum_i |Z_i|.
$$
Every step costs at most $C+1$, by taking the closed neighbourhood
of any available point in $U$. Consequently for $w<C+1$ at least
$$
     \left\lceil
     \frac{\Delta_d+1-|F|-w(d-|P|)}{C+1-w}
     \right\rceil                                                  \tag{6}
$$
steps on **every** such chain satisfy $|Z_i|>w$. At each of these
steps all the simultaneous conclusions in Sections 2 and 3 hold.
In particular on every such rank, for any prescribed basis $B$
and any $D\subseteq B$ with $\binom{|D|+3}{3}-1\le w$, some current
basis misses $L(B,D)$ (for nonempty $D$).
The expensive ranks need not be consecutive.

## 5. Scale and scope

Write $l=\log C$. For example take $d=\lceil C/l^2\rceil$.
By disjoint union $\Delta_d\ge M(d)$, and the
[Ramsey growth bound used here](RankLoss.md) gives
$M(d)=\Omega(C^2/l^5)$. Thus (1) holds with
$w=\lfloor c C/l^3\rfloor$ for sufficiently small absolute $c$
and any prescribed safe seed of size $o(C/l^5)$, using its entire
closed neighbourhood. At a least failure $|U|=\Omega(C^2/l)$
since the stopping account is $O(C^2/l^5)$. On the longer chain
in Section 4 the same order lower bound holds because even
$d(C+1)=o(C^2/l)$. Equation (6) gives $\Omega(C/l^5)$ expensive
steps there, each passing $\Omega(C/l^3)$ distinct actual bases
on to its immediate successor.

* A cover by at most $\lfloor w/3\rfloor$ basis-exchange families
  at every step funds the reduction. At the stop one may instead
  prescribe $\lfloor w/6\rfloor$ single directions and still
  retain half the budget for (3).
* With a common fixed $t\ge1$ and $k$ arbitrary comparison bases,
  (3) fits this half when $rk\le c_t C^{1/t}/l^4$ for a sufficiently
  small constant $c_t$. Thus even for a single direction of exchange
  per entrant ($t=1$), one can require nearly linearly many failures
  of direct replacement in the same optimum against one comparison.
* For any fixed $A>0$, take $k,r\le l^A$ and
  $t=\lfloor l/((2A+8)\log l)\rfloor$. Then (4) gives
  $H(L,r)=o(w)$. The very same entrants require growing omissions
  throughout a polylogarithmic comparison bank.

The argument uses neither the independence preprint nor a monotonicity
assumption on Ramsey jumps. It concerns exact **conditional** bases
on the common residual domain. They need not be global maxima of $G$.
In particular the result does not show that arbitrary packet deficits
give cheap covers. It isolates a cost for a specific attempted
conversion and forces failure of that conversion simultaneously in
many directions. No universal contradiction follows here.

[Finite checks](exchange_covers.py) test the covers, conditional
ranks, combined obstruction and actual induced output.
