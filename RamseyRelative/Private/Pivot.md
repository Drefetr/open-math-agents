# A single outside transversal pays

Work with the [alternating root](../Alternating/Split.md). On a
chosen sign the fixed exterior is $J=H[P]$, $|P|=N-6$ and
$\alpha(J)\le b=C-1$. Write $A,A',D,D'$ for the exterior rows
of $a,a',c,c'$ with $ac,a'c'$ missing and $ac',a'c$ retained.
A **top** is an independent $b$-set of $J$ and a **near set** an
independent $(b-1)$-set. A top transversal is an independent
subset of $P$ meeting every top.

The four rows are top transversals. Each shore's union meets
every near set. Also $A\cap D'=A'\cap D=\varnothing$. These
are original-sign facts from safe insertion and triangle-freeness.
The construction below takes all new contacts in the fixed
label set and uses no safety claim after changing the boundary.

**Theorem.** If even one top transversal $L$ is disjoint from
$A\cup A'$, a triangle-free graph of order $N+1$ at cap $C$
exists with induced exterior **exactly** $J$.

Either shore and either sign suffice. The point is the case of
a unique $L$, where the [earlier result](../Shared/Completion.md)
needed an additional middle row. This proof does not need a
second transversal, a Ramsey difference or a degree bound.

## 1. The private-top lemma

Take just $A,A',L$ as above, including the near condition at
$A\cup A'$. Choose $q\in L$. Suppose there is an independent
$B\subseteq P-(A\cup\{q\})$ meeting every **private top**
$$
                 I\cap L=\{q\}.
$$
There is no requirement to hit other tops. Then the same repair
exists. In particular any top transversal disjoint from $A$ and
omitting $q$ works.

**Proof.** Adjoin a path $x,y,z$ to $J$ with exterior rows
$A,L,A'$ in that order. Call the resulting graph $T$.
It is triangle-free. Its independence number is at most $b$.
Indeed an independent set using one site misses a top transversal,
and one using two must use $x,z$ and miss $A\cup A'$.

Put $U=N_J(q)$. Consider the following subsets of $V(T)$.
$$
 \begin{aligned}
 K  &=\{q\}\cup U\cup A,\\
 K' &=\{x,y,z\}\cup(L-\{q\})\cup(B-U).
 \end{aligned}
$$
They are disjoint. Both are bipartite, with the following parts.

| Set | First part | Second part |
|---|---|---|
| $K$ | $U$ | $\{q\}\cup(A-U)$ |
| $K'$ | $\{x,z\}\cup(L-\{q\})$ | $\{y\}\cup(B-(U\cup L))$ |

Here the overlap of $B$ with $L$ is assigned only once. The first
part of $K$ is independent by triangle-freeness, and the second
by the removal of $U$. Independence of the two parts of $K'$
uses the path adjacencies and $L\cap(A\cup A')=\varnothing$.

* A $b$-set in $T$ missing $K$ must use $y$. Otherwise it could
  gain $q$, whose only neighbours in $T$ are $U$ and $y$.
  With $y$ present it omits $x,z$, and replacing $y$ by $q$
  gives a top of $J$ missing $A$. This is impossible.
* A $b$-set missing $K'$ lies in $P$ and misses $L-\{q\}$.
  It is therefore a private top through $q$ and must hit $B$.
  Since it avoids $U$, that hit is in $K'$, again impossible.

Add a four-cycle with the two opposite rows given by the parts
of $K$ and the other two opposite rows by the parts of $K'$.
All four rows are independent in $T$, and adjacent rows are
disjoint. Hence there is no triangle. An independent set using
two cycle vertices uses an opposite pair and misses one of the
two transversals, so has at most $b-1$ old vertices. With at most
one cycle vertex the cap follows from $\alpha(T)\le b$.
This gives $|P|+3+4=N+1$ and changes no edge of $T$.

## 2. Applying both matched rows

If $q\in L-D'$ use $B=D'$ in §1. If $q\in L-D$ interchange
$A,A'$ and use $B=D$. This covers every case except
$L\subseteq D\cap D'$.

For that case keep $H[P\cup W]$ where $W=\{a,a',c,c'\}$.
Use the old row $E=N_H(p)\cap P$. Replace $p$ and the root
by a three-vertex path with successive rows
$$
           \{a,a'\}\cup L,\qquad E-L,\qquad\{c,c'\}.
$$
This includes the empty-$L$ case. All rows are independent and
consecutive rows are disjoint. Every independent $(b+1)$-set
of the kept graph uses one missing pair, by the top tests,
the same-shore near tests and the matching. Its exterior part
meets $E$ since otherwise it could take $p$, and misses $L$
since it avoids $D$ or $D'$. Thus each path vertex blocks it.
Using both path ends excludes all of $W$ and $L$, leaving
at most $b-1$ old vertices. This proves the theorem.

The proof also works with abstract rows and no host provided
the top, near and matching hypotheses hold and some independent
$E$ hits the near sets missing $A\cup D$ or $A'\cup D'$.
Only the last case used $E$.

## 3. Only one endpoint needs the near test

Fix the missing pair $ac$. The following conditions now suffice.

1. $X$ is a top transversal disjoint from $D'$ and $X\cup A'$
   meets every near set.
2. $Y$ is a top transversal disjoint from $X\cup A'$.

If $Y-D'$ contains $q$, apply §1 with $X,A',Y,D'$ in the
roles of $A,A',L,B$. Otherwise $Y\subseteq D'$ avoids $A$
as well as $A'$, so §2 works with the original anchors.
There is no requirement on $Y\cup D'$ at the near level.

In particular, take $X\subseteq A$ and $Y\subseteq D$ disjoint.
The [partition criterion](../Alternating/Split.md#2-exact-partition-criterion)
can use the full demand family at $a$ but **only the top
demands** at $c$. Reverse the roles for a second test.
For a singleton intersection, a failure requires the shared
point to have private top demands at **both** ends. For larger
intersections each endpoint must have a top demand, though
the forcing can be collective.

An equivalent useful search fixes any $X$ as in condition 1.
It suffices to find *any* independent hitting set of the original
top list in $P-(X\cup A')$. All members of the family of valid
$X$ must leave this search empty in a failure. In particular
one cannot assume the anchors must be the original rows.

## 4. What the two signs must supply in a failure

For each of the two signs and **each** of the four directed
endpoints $w$, let $w'$ be its shore mate, $s,t$ the two
opposite vertices, and
$$
       Z=P-(A_s\cup A_t),\qquad U_w=N_G(w)\cap P.
$$
In a failure every independent subset of $Z$ misses a top.
In particular the old selected row restricted to $Z$ misses
a top, so the opposite witness of [Split §3](../Alternating/Split.md#3-where-the-two-signs-must-differ)
occurs on an actual top at every endpoint.

Transfer [Coupling §1](../Shared/Coupling.md#1-a-necessary-alternating-walk-using-only-top-traces)
to these stronger quantifiers. A row on $U_w$ must include
the bare contacts, avoid $U_w-Z$, contain no edge of $J$, and
cover the opposite edges within $U_w$ occurring in tops missing
the bare contacts. Such a row is an independent top transversal,
since a missed top could gain the old root and $w$ safely.
Even one such row suffices by §2. Consequently **all eight**
directed systems must fail. Each has an odd alternating walk
between forbidden contacts, starting and ending with positive
edges supported on actual tops missing the bare contacts.
A negative edge is in $J$ and a positive edge is an opposite
edge activated as above. This follows by pinning the forbidden
contacts out and propagating as in Coupling. There is no near
activation and no private-top exception to the bare-contact filter.

If all four cross pairs have singleton common host contacts, the
two forbidden ends on each walk are the very same centre. Indeed
at the retained edge the unique host contact has both spokes on
the other sign. The walks are then closed, of length at least
five. At a given $w$ its two signs must force opposite values
at different centres. The obstruction has to occur on the
actual top lists even when both near lists are discarded from
these walk tests.

## 5. An independent corollary for triangle-free graphs

Let $T$ be any triangle-free graph of cap $b$ containing a path
$x,y,z$ with $d_T(y)\ge3$ and $N_T(x)\cap N_T(z)=\{y\}$.
Then **four** vertices can be added with all old edges fixed
at cap $b+1$. Take $J=T-\{x,y,z\}$ and use the path's three
rows. The top and near hypotheses follow from $\alpha(T)\le b$.
The middle row $L$ is nonempty, and $A,A'$ are disjoint by the
common-neighbour hypothesis. Thus $B=A'$ works in §1 at any
$q\in L$. In particular, in a graph blocking this four-vertex
extension, every two-edge path through a vertex of degree at
least three lies on a four-cycle. This is conditional on the
local graph structure and assumes no general Ramsey gap.
