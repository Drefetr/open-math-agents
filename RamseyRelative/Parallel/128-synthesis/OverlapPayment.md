# Keeping shared contacts in the Ramsey payment

The full $p+M(a)$ gain of [StarPayment](StarPayment.md) can
survive arbitrarily many shared contacts. The relevant loss comes
from repeated labels, and can be computed by a matching on each
actual selection. We also give a sharp criterion using only the
overlap graph and a uniform deficit. Every failure of that criterion
is realized by a physical host for the prescribed installation.

## 1. One graph and an exact price

In a four-clique-free graph $H$ of safe cap $C$ let $P$ be
independent. Safety excludes triangles and edges without tips.
Write $R_i=N_H(i)$ and let $F$ on $P$ join distinct labels whose
rows intersect. Let $B\subseteq P$ be the labels to double.

Take a triangle-free template $J$ with a map $f:V(J)\to P$ sending
adjacent positions to distinct nonadjacent vertices of $F$.
Keep $H$. Add one copy of each $i\in B$ on $R_i$, also joining
it to all originals in $P-N_F[i]$. Add $J$ with each position
on the row of its image. Add no edges between copies and template.
This combines [CrossSites §4](CrossSites.md) with full request rows.

The graph on originals, copies and template is triangle-free.
Every edge there has disjoint endpoint rows and stays bare. All
other new triangles lie over edges already supported by the
corresponding original. No four-clique or new support of an old
bare edge occurs. The gain in order is $|B|+|J|$.

For each $T\subseteq V(H)-P$ safe with witnesses in $H$, let
$A=A(T)$ be the labels individually returnable to $T$ in $H$.
They all return together by independence. On left side $A\cap B$
and right side $A$ join $i$ to $j$ when $j\notin N_F[i]$.
Let $\nu_T$ be maximum matching size. The exact output cap is
$$
 \max_T\left(|T|+|A|+|A\cap B|-\nu_T+
                 \alpha(J[f^{-1}(A)])\right).                    \tag{1}
$$
Indeed all versions of a label test precisely its old bare contacts
and link edges. On the available originals and copies use bipartite
matching and cover duality, then take the template optimum separately
for **that same** $T$.

Equivalently write $L_K=\bigcap_{i\in K}N_F[i]$. The copy surplus
$|A\cap B|-\nu_T$ is the maximum of zero and
$$
                 |K|-|A-L_K|                                    \tag{2}
$$
over nonempty cliques $K$ of $F[A\cap B]$. Indeed a doubled set
must be a clique, and every represented original or copy lies in
$L_K$. Conversely take all originals in $A\cap L_K$ and the copies
of $K$. Thus unused available labels disjoint from some doubled
row pay for repeats, even when those labels are absent from the
chosen output.

## 2. Sharp test without access to the traces

Suppose $\alpha(J)\le a$, $a\ge1$, and every safe set in $H$
meeting $P$ has size at most $C-a$. The following condition suffices
for the gain, and is necessary for a guarantee uniform over all
hosts with these overlap and deficit data. For every nonempty
clique $K$ of $F[B]$ and every independent $U$ of $J$, including
the empty set, require
$$
       \boxed{|K|+|U|-|f(U)-L_K|\le a.}                           \tag{3}
$$
Count distinct labels in the last term. If no colour doubles,
the template alone costs at most $a$. Otherwise apply (2) to the
available set of (1) and note that $f(U)\subseteq A$. This proves
sufficiency. More precisely an actual excess needs a common $T$
and a violating pair with
$$
    |K|+|U|> C-|T|-|A|+|A-L_K|,\quad
    K\subseteq A\cap B,\quad f(U)\subseteq A .
$$

**Realization for every $F$.** Give each of the $p=|P|$ labels a
private leaf. Add $a$ disjoint complete bipartite blocks. In each
larger shore put one private point per label joined to that label.
In the first larger shore also put a point for each edge of $F$
joined to both its ends. More generally use any multiset of shared
incidence sets whose pairs give precisely $F$. For a larger shore
of size $n_j$ give its opposite shore size $n_j-1$. There are no
other edges. This is bipartite. Its cap is $C=p+\sum_j n_j$,
attained by the leaves and larger shores. Using any label loses at
least one point per block, and the leaf pairs contribute at most $p$.
For **every** nonempty $A\subseteq P$ take all smaller shores and
the leaves outside $A$ as $T$. Precisely $A$ is available and
$|T|+|A|=C-a$. This extends the common deficit control of
[RecoveryLayers §5](RecoveryLayers.md).

For a violating pair in (3) use $A=L_K\cup f(U)$. Take $T$, the
originals of $L_K$, copies of $K$, and $U$. Its size is
$C-a+|K|+|U|-|f(U)-L_K|>C$. Thus even the exact shared incidence
sets and the deficit through every nonempty group need not improve
(3). This concerns the specified wiring. The controls are below
failure order and other maps or constructions may work.

## 3. A full Ramsey payment without clearing the intersections

Choose a palette $Q\subseteq P$ of pairwise disjoint rows. For
a positive integer $b$, suppose
$$
 |Q|\ge a+1+\lfloor M(a)/b\rfloor,\qquad
 |K|+|Q\cap L_K|\le\lceil a/b\rceil
                 \quad(\varnothing\ne K\text{ a clique in }F[B]). \tag{4}
$$
Here $M(a)$ is maximum triangle-free order at independence at most
$a$. Properly colour a Ramsey extremizer greedily with $a+1$ colours
using its degree bound. Split classes into pieces of size at most
$b$, using at most $\lfloor M(a)/b\rfloor$ additional colours.
Assign distinct palette labels to the pieces. For $|U|=j$ there
are at least $\lceil j/b\rceil$ labels, of which at most
$|Q\cap L_K|$ are in $L_K$. Since $j-\lceil j/b\rceil$ is
nondecreasing, (4) implies (3).

Consequently in a remainder after $q$ deletions from a graph of
maximum order at cap $C$ one must have
$$
                       q\ge M(a)+|B|.                             \tag{5}
$$
It is strict in [HubPlacement](HubPlacement.md) if the deletion
includes the selected hub and $P$ misses its profile class.
The extra originals in each copy row are isolates by the very
disjointness used to join them. No source is a nonisolate in
any row, and adjacent template rows are disjoint. These are the joint
profile requirements. All statements apply after any common preliminary
deletion, with $q$ counting it and all data recomputed there.

For example let $F$ be a disjoint union of cliques of sizes at most
$w<a$. Put $b=\lfloor(a-1)/w\rfloor$. If the number of components
is at least $a+1+\lfloor M(a)/b\rfloor$, take one representative
per component. Every $K$ then meets just one component and its
common closed neighbourhood has just one representative. Thus
**all** $p$ requests double and the full template fits. The width
$w$ can grow, and a component can have arbitrarily many points
shared by all its members. The realization above supplies actual
controls. With $t$ common points per nonsingleton component, clearing
intersections for the entire pool first would spend at least $t$
per such component. This saving is unbounded.

A useful contrapositive holds for an arbitrary overlap graph.
For a palette of the stated size and $q<M(a)+p$, taking $B=P$
forces a clique $K$ with $|K|+|Q\cap L_K|>\lceil a/b\rceil$.

## 4. Packing witnessed cliques without a large palette

When $M(a)>q$, an available full template alone would already win.
The following application works even when the template alone fits
inside the deletion bill. Let $1\le r\le a$. Take two disjoint
$r$-sets $Q_0,Q_1$ in $P$ with no $F$-edge **between** them.
Inside either set allow arbitrary intersections. Use $K_{r,r}$ as
template with the two shores bijectively labelled by these sets.
Assume $q\ge2r$ since otherwise the template alone gives a gain.

For an integer $0\le t\le a$ let $B_0$ consist of any labels $i$ satisfying
$$
            \max_{j=0,1}|N_F[i]\cap Q_j|\le t\le a .
$$
For every $B\subseteq B_0$ of size greater than $q-2r$ there
is a nonempty clique $K\subseteq B$ and **one** exterior $T$
as in (1) with $K\subseteq A=A(T)$ and
$$
  |K|+|Q_j\cap L_K|>
       C-|T|-|A|+|(A-L_K)-Q_j|                                  \tag{6}
$$
for one shore $j$. Indeed (1) must exceed $C$ by maximum order.
A template contribution alone cannot break the deficit bound.
Use (2) and the larger of $|A\cap Q_j|$, cancelling the terms
outside $L_K$ that lie in that shore. This proves (6), even with
$A\cap Q_j\cap L_K$ on the left. In particular $|K|\ge a-t+1$.

Consequently there are at least
$$
      \left\lceil\frac{(|B_0|-q+2r)_+}{a-t+1}\right\rceil
$$
vertex-disjoint cliques of order $a-t+1$ in $F[B_0]$, each
contained in an actual safe selection meeting the pool. Repeatedly
take that many vertices from a witnessed clique and remove just
those vertices from the copy list. Keep the graph, both shores and
the pool fixed. The full witnessing clique at each step obeys (6),
and its original safe witness $T\cup A$ has deficit less than
$|K|+t$. Witnesses may vary between steps.

For instance when $r=a$ and $|B_0|=q$, the matching of original
labels to copies alone could repay only the deletions. This test
still requires at least $\lceil2a/(a-t+1)\rceil$ disjoint cliques.
The remaining obstacle includes finding such pools and shores in
the same extremizer, or exploiting the simultaneous trace losses
when both the overlaps and the availability of requests concentrate.

[Physical checks](overlap_payment.py).
