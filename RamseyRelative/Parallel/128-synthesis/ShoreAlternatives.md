# Opposing maxima after distributing shared contacts

At the tight remainder of [RelayRecovery §4](RelayRecovery.md)
we can eliminate the split-triangle alternative of
[SharedRelayLoss §3](SharedRelayLoss.md) from the new installation.
The resulting obstruction involves **two families of full maxima**.
One maximum on one shore has a list of indispensable omissions.
Each omission has a responding maximum on the opposite shore, with
exactly that one omission in common. We give a lower bound on the
size of this list and a direct order gain when the responses fail.

## 1. A tree and a bare edge

Let $R$ be four-clique-free of intrinsic safe rank $c$. Safe sets
exclude triangles and edges without a common neighbour in $R$.
Suppose every maximum meets $X\cup Y$, where $X,Y$ are nonempty
independent sets joined completely by bare edges. At the application
$|R|=M(c)$ and comparison holds at this smaller cap, so adding one
vertex at cap $c$ is impossible. The construction itself works at
any order.

Open a nonempty independent set $P$ of $p$ relays outside the shores,
leaving $W=V(R)-P$. A row is a safe subset of $W$ in $R$. A set
passes a row if it misses the row's induced isolates and contains no
induced row edge. A relay blocker is a bare neighbour singleton or
the opposite pair of a triangle through that relay. Say a row tests
a blocker if it contains one of its points as an isolate or contains
the whole opposite edge.

Assume a tree on $P$ in which each edge has a row testing every
blocker of both endpoints. Different edges can use different rows.
For $p=1$ this is vacuous. Choose two more rows $S_X,S_Y$ containing
their respective shores as isolates. Their intersection $Z$ misses
both shores by the complete join.

For any partition $Z=A\sqcup B$ install on $R[W]$

* one site for each tree edge with its prescribed row,
* two sites with rows $S_X-B$ and $S_Y-A$, joined by one edge.

Each site sees precisely its row in $W$. There are no further
site edges. The joined edge is bare since the shortened rows are
disjoint. Row safety prevents four-cliques and ensures no edge
bare in $R$ acquires a tip. Thus an output safe set has an exterior
part $T$ safe in $R$ passing all selected rows. This implication
allows losses of old tips.

If $j>0$ tree sites are selected, their forest has at least $j+1$
endpoints. All these relays can accompany $T$ simultaneously in
$R$ by the tests and independence. This pays for the $j$ sites and
at most one joined site. Hence an excess requires **exactly one
joined site and no tree sites**, and $T$ is a maximum in $R$ inside
$W$. For the $X$ site it misses $X$ and hits $Y$, and conversely
for the other site. In particular there is no need for a common
safe union of all relay neighbourhoods.

## 2. A simultaneous obstruction

For $i=X,Y$ let $\mathcal D_i$ consist of the inclusion-minimal
subsets $D\subseteq Z$ for which some maximum $T\subseteq W$
passes $S_i-D$. Keep an actual such $T$ with each record.
These are tests in the original remainder. Their failure to certify
a gain need not mean the output has an excess.

Every $D$ lies in its witness $T$. Indeed restoring a missing
contact $z\notin T$ cannot create a selected row edge or turn a
retained vertex into an isolate. More precisely for each $z\in D$,
in $S_i-(D-\{z\})$ either $z$ is isolated or it has a neighbour in
$T\cap(S_i-D)$. Otherwise restoring it would preserve passage.
This reasoning does not assume that passage is monotone.

By Section 1, unless some partition gives a gain, for **every** $A$
either $Z-A$ contains an $X$ record or $A$ contains a $Y$ record.
Indeed any passing omission set contains a minimal one by finiteness.
Suppose neither family has the empty record, so neither full row
admits a one-sided maximum. Then the following conclusion holds
in both orientations.

Take an inclusion-minimal subfamily of the labelled records still
defeating every partition. Fix **any** surviving $Y$ record $D$.
There is an allocation $A$ defeated only by that record in this
subfamily, so $D\subseteq A$. For every $z\in D$ move $z$ out
of $A$. This kills the sole $Y$ violation and cannot introduce
another on that side. Consequently some surviving $X$ record
$D_z$ has
$$
                 D_z\cap A=D_z\cap D=\{z\}.
$$
Thus the
same $Y$ maximum contains all of $D$, and for each $z$ a responding
$X$ maximum contains $z$. The intersection identity concerns the
omissions. If $Z$ consists of isolates in both full rows, each
record is exactly $T\cap Z$, so the identity holds on the actual
traces as well. Responding records are distinct, though in general
their witnessing maxima may coincide.

In particular an absence of this configuration certifies a gain.
One may find a partition directly by greedily shrinking a hitting
set of the $X$ records. If the resulting $A$ contains no $Y$
record, the installed graph has order $|R|+1$ and cap at most $c$.
The test is sufficient even when shortening a row creates new pins.

## 3. How many contacts must be shared?

Let $L_i\subseteq W$ meet every relay blocker untested by the full
$S_i$. For instance under the common neighbourhood hypothesis of
[SharedRelayLoss](SharedRelayLoss.md) one can take
$S_i=i\cup(U-N_R(i))$, $L_i=U\cap N_R(i)$, where $U=N_R(P)$
is safe and the bare relay neighbours are isolated in $U$.
Here $N_R(i)$ denotes the union of neighbourhoods on that shore.

For each record and its witnessing maximum, every active blocker
meets $L_i\cup D$. A tested blocker avoiding $D$ would still be
tested. Project each active blocker to any such point. The projected
graph has a matching saturating $P$. Otherwise a vertex cover of
size below $p$ lets us drop its exterior points from $T$ and insert
the uncovered relays, exceeding $c$. Hence with ranks frozen in $R$,
$$
             |D|\ge p-s_R(L_i).
$$
If both families lack the empty record, put
$h_i=\max(1,p-s_R(L_i))$. Let $Z_*$ be the union of the records in **any** minimal
subfamily still defeating every partition. Section 2 shows
that every point in this union occurs on both sides in a pair
with singleton intersection. Moreover
$$
                  |Z_*|\ge h_X+h_Y-1.
$$
Indeed take any such pair and count its union. The response
construction also needs at least $h_Y$ distinct responding $X$
records and vice versa. At equality, each pair meeting in one
point covers the whole union and has both minimum sizes.
In fact all $h_Y$-subsets of the union must be $Y$ records and
all $h_X$-subsets must be $X$ records. Assign an arbitrary
$h_Y$-subset to the first site. The complement is too small to
contain an $X$ record, forcing exactly the assigned subset on
the other side. Reverse the roles for the second assertion.
For isolated overlap this forces the full corresponding layers
of maximum traces on $Z_*$.

## 4. Controls and limit

In the split control of SharedRelayLoss the two full rows are
$Xbuv$ and $Yauv$. Keep $u$ on the first and $v$ on the second.
The resulting rows $Xbu,Yav$ are independent, and the joined
installation gains a vertex at unchanged cap. Each side does have
a maximum missing the relay. In fact the two relevant maxima are
$Yatuv$ and $Xbtuv$. Their minimal omissions are respectively $\{u\}$ and $\{v\}$. The full unjoined installation fails.

Conversely take any positive number of disjoint edges in addition to $XY$ and open just one
endpoint of one extra edge, with mate $z$. Append $z$ to each shore row. Both families consist
of $\{z\}$ alone and either allocation gives a real excess by
taking the opposite shore, $z$, one endpoint per untouched edge
and the site missing $z$. This family falls below Ramsey order
by the five-cycle construction on pairs of rank units.
The unresolved step is to exclude the paired records or a full
one-sided maximum at tight order for some feasible choice of rows.

[Finite checks](shore_alternatives.py) recompute all tips after
installation. These are local controls, with no numerical comparison
claim.
