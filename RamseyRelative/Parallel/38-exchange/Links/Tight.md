# Disjoint maxima with intrinsic safety

Use the notation of [the exchange test](README.md#1-exact-test-with-intrinsic-markings).
This note separates the equality for one missed maximum, the equality
for a whole neighbourhood, and the first-failure order constraints.
All statements are paper proofs.

## 1. What a missed maximum has to pay

Here $H$ can be **any** $K_4$-free graph with $S(H)\le C$. Use its own
marks throughout this section. Suppose $A$ is independent, $S$ a safe
$C$-set disjoint from $A$. For $U\subseteq A$ let
$D_U=S\cap N_H(U)$ be the contacts in $S$, and $F_U$ those contacts
having at least one bare edge to $U$. On $D_U\setminus F_U$ put an
edge in $J_U$ for each adjacent pair with a common neighbour in $U$.
Write $\tau$ for vertex-cover number. Then
$$
 |U|\le |F_U|+\tau(J_U)
       = |D_U|-\alpha(J_U)\le |D_U|.                         \tag{2}
$$
To insert $U$ we must remove $F_U$ and cover $J_U$, and that suffices.
The rest of $S$ stays safe, and no triangle uses two members of $U$.
This proves (2) and gives a new maximum for every optimal deletion
when the first inequality is an equality. In particular if
$|D_U|=|U|$, **every** contact has a bare neighbour in $U$.
This says nothing about its other edges. The weaker last bound also
follows by just deleting all contacts. Hall's theorem matches $A$
into $S$ by edges of $H$.

If every independent row misses a safe $C$-set, call $H$ blocked.
Then $|H|\ge C+\alpha(H)$ by taking a largest independent row. The
stronger $2C$ bound for an ordinary blocked side need not hold.
In $K_{k,k,k}$ the cap is $2k$ and any row misses two entire classes.
A safe maximum need not itself be an admissible row.

## 2. Exact decomposition at global equality

Assume $H$ blocked. Take independent $A$, $B=N_H(A)$ with
$|A|=|B|=a$, and $X=V(H)\setminus(A\cup B)$. On all smaller domains
freeze the **$H$** marks. Then the following statements hold.

1. The safe ranks of $A\cup B$ and $X$ are $a$ and $C-a$ respectively.
   Both $A$ and $B$ are safe. All contacts in $B$ have a bare neighbour
   in $A$, and $A,B$ admit a perfect matching by graph edges.
2. Every safe maximum splits into maxima of these two ranks. The first
   domain is blocked at $a$ with frozen marks. For every independent
   $I\subseteq X$, some maximum $R$ on $X$ avoids $I$ and has $B\cup R$
   safe. In fact every such $R$ combines with **every** local safe set
   on $A\cup B$. Given the ranks and safety of $B$, these two
   disjointness tests also suffice for blockage of $H$.
3. $\alpha(H)=a+\alpha(H[X])$. If $A$ was chosen largest among sets
   attaining neighbourhood equality, allowing the empty choice, every
   nonempty independent $I\subseteq X$ has $|N_{H[X]}(I)|>|I|$.

For the proof apply (2) to a maximum missing $A$. It contains all of $B$
and a set $R\subseteq X$ of size $C-a$. The assertions on contacts and
matching follow from (2) on all subsets. Any safe subset of $X$ combines
with $A$ by anticompleteness, proving the rank on $X$. Any safe subset
of $A\cup B$ combines with $R$. A crossing conflict would lie in
$B\cup R$, as there are no edges from $A$ to $X$ and all forbidden
sets are cliques. This gives the other rank and the splitting. Project
a missed maximum for a row in the first domain. For $I$ in the second
domain instead use the row $A\cup I$ to force all of $B$ again.
Conversely choose the missed local maximum and the compatible $R$
separately. As in [report 38 §3](../README.md#3-disjoint-maxima-and-equality),
each such $R$ also stays safe intrinsically on $X$. An edge of $R$
cannot rely on a witness in $A$ by anticompleteness or in $B$ by
safety of $B\cup R$. The independence formula follows from the first rank and
the absence of $A$–$X$ edges. Finally
$N_H(A\cup I)=B\cup N_{H[X]}(I)$, so expansion and maximality give the
last assertion.

This is the counterpart of [Blocker §1](../../../Traces/Blocker.md).
Neither isolation nor the complete bipartite conclusion follows.
For nonisolation one can use just one rooted group of
[the construction](Construction.md) without the helper. Adjoin the path
$t-b-a$ at its root $t$, adding only $tb,ba$. The original group has
cap ten and every row misses a maximum avoiding $t$. Combine it with an
endpoint of $ab$ outside the row. This proves blockage at eleven, but
$A=\{a\}$ is tight with an external edge from $B=\{b\}$.

Here is also a small example where $B$ contains edges and there is **no
bare perfect matching**. Take
$$
 A=\{x,y,z,p,r\},\qquad B=\{1,2,3,4,q\}.
$$
Join $q$ to $A$, join $p,r$ to all four numbers, add the path
$1,x,2,y,3,z,4$ and add $13,14,24$. These are all the edges. The
numbered graph is a path, and every triangle uses one of $p,r$ and
one numbered edge, so there is no $K_4$. The bare edges are the long
path and the star at $q$. A bare-independent six-set would have to
omit $q$ and use $p,r$ and the unique independent four-set of the
long path, all four numbers. This contains a triangle. Both shores
are safe five-sets.

A row on just one shore misses the other. A mixed independent row avoids
$p,r,q$. Up to reversing the long path it lies in $\{x,3,4\}$ or
$\{x,y,4\}$ (the two possible numbers off $y$ are adjacent). These
miss the safe five-sets $\{p,r,y,z,1\}$ and $\{p,r,1,2,z\}$ respectively.
Thus the graph is blocked with $N(A)=B$, but all four numbers have only
three possible bare mates $x,y,z$.

## 3. Matching outside the deleted link

Return to $H=G-D$ with one or two deletions, $S$ any intrinsic top of
$H$. For **each** $u\in D$ set
$$
 L=N_G(u),\qquad Z=S\cap L,\qquad X=S\setminus L.
$$
Even a nonindependent $U\subseteq L\setminus Z$ satisfies
$$
 |X\cap N_G(U)|\ge |U|.                                      \tag{3}
$$
Indeed $Z\cup U$ is safe in $G$ as a subset of $L$. Remove all contacts
of $U$ in $X$ and insert $U$, leaving $Z$ untouched. No surviving
outside point can participate in a new conflict. This is an **ambient**
swap. A newly bare edge in $H$ could invalidate the intrinsic version.
Hall gives a matching of the entire omitted neighbourhood to $X$.
The other deleted vertex is included if it belongs to $L$.
The two matchings for the two roots need not be disjoint.

The exact equality test for this swap keeps $Z$ fixed. Among the
contacts in $X$ force out those with a bare edge to $U$ or making a
triangle with one point of $U$ and another of $Z\cup U$. On the rest
cover all edges having a common neighbour in $U$. The same proof as
(2) gives the exact removal cost, at least $|U|$. Thus at equality in
(3) every contact is forced individually, and exchanging all of them
for $U$ gives another ambient maximum. For independent $U$, a triangle
forcing an individual contact out must use $Z$. If $U$ consists of original bare
neighbours of $u$, every contact at equality has a bare edge to $U$.

For example let $A$ be a maximal independent subset of $L\cap V(H)$
and let $S$ miss $A$. Such $S$ exists for **every** such $A$ at a
blocked single deletion. For a pair it must be justified for the
chosen row. All old bare neighbours in $H$ belong to $A$, so $Z$
contains an edge marked in $H$, or else $u$ could return. All of $Z$
has neighbours in $A$ by maximality, and (3) charges $A$ separately.
Consequently
$$
 |S\cap N_H(A)|\ge |A|+|Z|\ge |A|+2.
$$
For an arbitrary independent $A\subseteq L\cap V(H)$ missed by $S$,
equality $|S\cap N_H(A)|=|A|$ requires **no** contact to $Z$ and hence
only bare payments in (3) for $U=A$. If the other deleted vertex is
in $L$, (3) applies to $A$ together with that vertex as well.

## 4. Paying by a smaller cap

Write $\Delta_j=M_3(C)-M_3(C-j)$, $d=|D|\in\{1,2\}$. At first failure,
any $T\subseteq V(H)$ hitting all intrinsic $(C-j+1)$-sets, $1\le j\le C$,
satisfies
$$
 |T|\ge\Delta_j+1-d.
$$
Delete the entire transversal. The remaining induced graph has cap at
most $C-j$ by heredity of intrinsic safety upwards, so its order is
at most $M_3(C-j)$. This applies in particular to a safe maximum that
hits every maximum, without claiming it is independent. It applies to
each top-hitting row and to a union hitting all nears with $j=2$.
With $D$ empty the same argument gives $\Delta_j+1$.

For any nonempty independent $A\subseteq V(H)$ of size $a$, outside its
closed $H$-neighbourhood an intrinsic safe set can adjoin $A$ in $G$.
Thus
$$
 |N_H(A)|\ge\Delta_a+1-d-a.                                  \tag{4}
$$
For $a<C$ we have $\Delta_a\ge3a$ by repeated
[one-pair gluing](../../../Gluing.md) with a disjoint edge. Explicitly
in a nonempty triangle-free block take a point $p$, a fresh edge $rs$,
join $s$ to $N(p)$ and add a point adjacent to $p,r$. This is
triangle-free. If both $s$ and the last point occur in an independent
set, its old part can add $p$ in the old graph. Otherwise it uses at
most one new point. This gains three for one unit of cap. Starting
with an edge gives $M_3(C)\ge3C-1$ for $a=C$. No four-unit gap is used.

A minimum host with a triangle has $C\ge5$ by the nonbipartite link
test and neighbourhood safety. Hence global tightness in (4) at
$|N_H(A)|=a$ is impossible except $d=2,a=1$. In that case the point
must have degree three in $G$, seeing both deleted vertices, and
$\Delta_1=3$. Indeed for any $z$ the non-neighbours off $z$ together
with a largest independent subset of $L_z$ have induced cap at most
$C-1$ by adjoining $z$ in $G$. This gives
$d_G(z)\ge\Delta_1+\alpha(L_z)$ as in [Contact](../../../Contact.md).
So this degree-three point has **only bare edges**, and the two deleted
vertices are nonadjacent. Conversely such a common bare neighbour of
degree three gives singleton equality. This is a conditional shape
statement, not a realization at first failure.
