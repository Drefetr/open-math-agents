# Transferring one row price to a Ramsey template

The long paths in [ExteriorPaths §6](ExteriorPaths.md) can
all be stopped near their starts. In fact on the same family
we can transfer the full price to arbitrarily many disjoint
rows whose **union had price zero**. One common set of new
bare contacts suffices. The order gain can be $M(a)$ in place
of $a$.

The general test has a marked version in the original graph.
There the two ends of a selected link edge can divide the work
of blocking a target's neighbours. The obstruction is measured
in a single maximum, with a deduction for all targets that can
be inserted together.

## 1. Clearing targets

Let $B$ be four-clique-free of safe cap at most $c$. Safety
excludes triangles and edges without a tip. Take an independent
row $I$ of avoidance price
$$
 a=c-\max\{|S|:S\text{ safe in }B,\ S\cap I=\varnothing\}>0.
$$
For each $i\in I$ add edges to an independent set $R_i$
outside $I$ at original distance at least three from $i$
(infinity allowed). These edges are simultaneously bare.
A triangle using two additions would require an edge within
$I$ or within some $R_i$. Denote the result by $B^+$.
The price of $I$ remains exactly $a$.

Take independent target rows $X_j$ outside $I$. They may have
edges between rows. To clear $x$ from $i$, ask that every
blocker of $x$ in $B$ **outside $I$** meet the bare neighbours
of $i$ in $B^+$. Blockers are bare neighbour singletons and
opposite pairs on triangles. This uses the same $R_i$ across
all tests. New edges at $x$ have their other end in $I$.

Write $L_j(J)$ for the points of $X_j$ cleared from at least
one $i\in J$. For any nonempty index set $D$ with independent
union $X_D$, let $L_D(J)$ be the union of its lists. Then
$$
 f_{B^+}(X_D)\ \ge\
 a-\max_{J\subseteq I} (|J|-|L_D(J)|).                         \tag{1}
$$
Here $f$ uses the same cap $c$. Indeed for a safe $T$ avoiding
$X_D$ put $J=T\cap I$. Replace $J$ by **all** of $L_D(J)$.
Every listed target's old blockers outside $I$ miss a required
point, since that point conflicts with a selected source.
Independence permits the simultaneous insertion. The result
avoids $I$ and has size at most $c-a$. This proves (1).
It suffices to test traces $J$ of the selections in question.
In particular a matching saturating $I$ into each $X_j$ along
clearances transfers the full price to every row.

More generally if the desired price on $X_j$ fails by a
selection $T$ of size $c-d$, then
$$
               |J|-|L_j(J)|\ge a-d .
$$
Even targets not cleared individually count if every blocker
meets the **union** of the bare neighbourhoods of $J$.
In this stronger version the lists need not come from a
bipartite matching.

## 2. Spending the same price repeatedly

Under full transfer take a triangle-free template of independence
at most $a$. Assign any of $I,X_1,\ldots,X_t$ to each position,
requiring disjoint rows across template edges. Join each site
to its row. All site contacts and template edges are bare.
A selection taking a site misses its row and thus has at most
$c-a$ old points, so this installs the entire template.
In particular $M(a)$ pairwise disjoint rows suffice for
$M(a)$ sites, where $M(a)$ is the maximum triangle-free order
at independence at most $a$. More economically we only need
as many disjoint rows as colours in a proper colouring of the
template. With a single target of price at least $a-b>0$
one may instead join groups of $a$ and $a-b$ sites completely.

This gives the [JointCutCredit](JointCutCredit.md) test on
the **original** hub cut as well. Use its $B=G-Y$, nonempty
$Q$, cut $A$, $c=C$, and compute the initial price only on
safe selections avoiding $A$. Keep $I,X_j,R_i$ outside
$A$ and the labels $h,Q$. Install the extra bare contacts
on the surviving exterior after the ordered replacement.
Previously nonadjacent endpoints could
both see an ordered site. To be precise, impose the following
additional check on each new pair $i,z$:

* No ordered site has both $i,z$ in its exterior row.

This condition is needed. Equivalently it suffices to use
distance at least three in $B$ and check the mixed rows
separately, since individual old label rows already pass.
The check keeps all new contacts bare and leaves all link edges unchanged. On returning
ordered sites, the selection is safe in $B$ and still obeys
all added bare exclusions, since the returned labels are
outside both endpoints. The exchange proving (1) avoids
$A$. Thus the profile comparison including the order tie
gives, for a template of order $q$,
$$
                   q+|Q|\le |Y|+|A|.                             \tag{2}
$$
In checking (1) in this application it is enough that the
exchange produces a safe set in $B$ avoiding $I,A$.

## 3. The entire long-path control

Take $a$ disjoint copies of the cycle on $0,1,\ldots,2m$
in cyclic order with one leaf $i$ at $0$, $m\ge2$. Let $I$
be the leaves. The cap is $a(m+1)$ and the price of $I$
is $a$ by the odd cycle bound. The leaves together with
$2,4,\ldots,2m$ in each copy attain the cap avoiding every
odd point. In particular no nonempty row on odd points
alone has positive price.

Use targets at positions $1,3,\ldots,2m-3$, one row per
position across all copies. In each copy join $i$ to
$2,4,\ldots,2m-2$. These are legal additions. Both neighbours
of each target are now bare neighbours of its leaf. Thus
every target row has price at least $a$, simultaneously.
In fact each has price exactly $a$ by deleting that position
from the odd points together with $i$ in each copy.
With just position 1 the contact to 2 already suffices.
This works at arbitrary path length.

There are $m$ disjoint funded rows including $I$. For
$m\ge M(a)$ the whole Ramsey gain follows immediately.
These controls have low order for their cap. They separate
the old and new prices on the prescribed contacts, without
claiming that other choices of rows were impossible.

## 4. Two sources on a marked blocker

In a maximum-order graph $G$ at cap $c$ take independent
requests $A$ of size $a>0$ and a safe row $I$ outside $A$
as in [ExteriorPaths §5](ExteriorPaths.md). Passing $I$
means missing its induced isolates and taking no internal
edge. Assume any originally safe selection off $A$ passing
$I$ can take all of $A$. In particular use the whole link
of any single request.

Choose independent $X$ outside $A\cup I$. Add the contacts
$iR_i$ of §1 outside $A$, now requiring $R_i\cap R_j$ empty
on every internal edge $ij$ of $I$. This rules out the
additional two-edge triangle possibility. In the augmented
graph replace $A$ by $a$ sites on $I$ and one on $X$ joined
to the former. No added contact receives a site tip. Internal
edges of $I$ already had original tips, and $I$ is triangle-free.
Thus the same excess argument as in ExteriorPaths forces one
original size-$c$ safe $T$ off $A,X$ respecting every added
exclusion. Indeed a selection taking sites on $I$ can return
$A$ and an excess must instead use the lone site on $X$.

Let $\mathcal F$ consist of the singleton and pair blockers
of $I$ selected in $T$. Take **any** minimum cover $J$ of
$\mathcal F$. For $D\subseteq X$ let $\tau_D$ be the cost
of hitting all original blockers of its members contained
in $T-J$. Then
$$
            \boxed{\quad |J|\ge a+\max_{D\subseteq X}
                                     (|D|-\tau_D).\quad}          \tag{3}
$$
Remove $J$ and the hitting points, insert $D$, then return
$A$. This is safe in $G$, since $D$ is independent and
outside $I$, and the selection still passes $I$. Its size
proves (3). New contacts are used to restrict $T$ only.

For a precomputed version list at each blocker $F$ of $I$
all $x\in X$ whose original blockers outside $A$ each meet
the union of the augmented bare neighbourhoods of points
of $F$. One may also ignore blockers meeting $X$.
For selected $F$ every listed target has no blocker inside
$T$, since all of $F$ is present. Taking the union $L$
of lists of $\mathcal F$ gives
$$
                         \tau(\mathcal F)\ge a+|L|.              \tag{4}
$$
Thus if every possible active family has smaller difference
$\tau-|L|$ than $a$, the construction gains order. For
example assigning distinct targets to all blockers suffices.
Each assignment can divide the target's blockers between
the two ends of a link edge. A target may also be cleared
collectively by several active blockers in (3).

**Simplification for full clearance.** In fact $L$ must
be empty in this maximum. Even without removing $J$, any
$x$ in $L$ could be added to $T$ in the original graph,
contradicting the cap. Since some blocker of $I$ must be
active (otherwise return $A$), it suffices to give every
blocker a nonempty list. Different blockers can reuse a
single target. This sharpens the sufficient test following
(4) and leaves (3) useful for partial clearance. For an
operation which also permits triangles to prevent two
blockers from coexisting, see [ShiftJoins](ShiftJoins.md).

## 5. A target requiring both ends

Use the triangle $hij$, the paths $i,w,q,x$ and $j,v,p,x$,
and no other edges. The cap is four. Without $h$ the three
bare edges $iw,jv,xp$ give the upper bound. With $h$ take
at most one of $i,j$. If neither is taken the remaining
five vertices induce a bare path. With $i$ selected one
loses $w$ and has the bare path $q,x,p,v$ left, and the
other choice is symmetric. The set $i,j,p,q$ attains four.

Take request $h$, row $\{i,j\}$ and target $x$. We cannot
add a bare edge from $i$ to $q$ or from $j$ to $p$ because
of $w,v$ respectively. Add $ip,jq$ together instead.
The two ends now clear $x$ jointly. The empty family and
the family consisting of $ij$ both have difference zero
in (4). Hence we may keep $h$ as the original site and
add a new point adjacent to $h,x$ at cap four. This is a
local construction below maximum order.

[Checks](transferred_prices.py) cover the long paths, common
template and shared clearing at a marked edge. The open step
is to find sufficient simultaneous clearances in a genuine
extremizer. Dense distance-two contacts or incompatible
additions at adjacent sources can prevent the proposed choice.
