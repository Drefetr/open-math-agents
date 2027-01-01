# Moving the contacts of common tips in one graph

[ConditionalWiring](ConditionalWiring.md) left the case of
nearly complete common-tip support. Here we allow even **every
pair** to have many common tips. Keep the tips, change their
contacts to the candidates, and install edges on the candidates.
The risk is an excess using no full site. We give an exact
test, including the old graph alone. When the installed edges
form a matching this is a system of additive inequalities over
one fixed family of exterior selections. The contributions
can have either sign.

In §4 a connected family admits no gain with the specified
packets by deleting fewer than $t$ points and adding bare
edges on the candidates. Even a single prescribed pair change
at a time breaks the cap, in either orientation. Joint changes
give $t/2$ extra vertices at unchanged cap. This separates the
operations below full order.

## 1. Exterior selections and the order formula

Use the [MatchedWiring](MatchedWiring.md) setup. Let $H$ be
four-clique-free of safe rank at most $c$. Safety excludes
bare edges and triangles. A safe row $D$ bounds clear selections
by $c-p$, where clear means originally safe and containing
neither an isolate nor an edge of $H[D]$. Let $B$ be an
**independent** candidate region, $W=V(H)-B$, $D\subseteq W$.
Take $t$ independent owners $X\subseteq W-D$.

There are $r\le p$ packet rows. Each has an owner $x$ and
form $E\cup(D-N_H[E])$, where $E$ is $\{x\}$ or a subset of
$N_H(x)$, $E\subseteq W$, and $|D\cap N_H[E]|\le p-r$.
A row is blocked if the selection contains an isolate or an
edge of the induced row. Assume the coverage condition: on
a clear selection $T$ an owner without a blocked packet is
absent and insertible into $T-B$. These hypotheses refer to
the **original** graph.

Choose a triangle-free graph $Q$ on $B$. For every $w\in W$
retain any subset of its contacts into $B$ independent in $Q$,
erasing the others. Install $Q$ and keep $H[W]$. Finally add
mutually nonadjacent sites with the $r$ packet rows and $f\ge1$
copies of the full row $D$. All sites see only $W$ and retain
their prescribed rows even if a contact was erased elsewhere.

There is no triangle on a $Q$-edge, by the independent contact
rule. Before adding sites the only triangles are surviving
original ones. Each site row was safe in $H$, so it contains
no triangle and gives no original bare edge a tip. This proves
four-clique exclusion. Edges inside $W$ can lose all their
tips and sometimes regain one through the sites.

Let $\mathcal R$ consist of the subsets of $W$ safe with
witnesses frozen in this **output**, sites included. This family
is independent of $f\ge1$ and its members are originally safe.
For $R\in\mathcal R$ write

* $u(R)$ for the number of unblocked packets, counted with
  multiplicity,
* $A'(R)$ for the points of $B$ individually safe to add to
  $R$ in the output, and $A(R)$ for the original analogue,
* $J(R)=1$ if $R$ is clear and zero otherwise.

The exact output rank is
$$
 \boxed{\quad
  \max_{R\in\mathcal R}
  \bigl(|R|+u(R)+fJ(R)+\alpha(Q[A'(R)])\bigr).
 \quad}                                                         \tag{1}
$$
Indeed sites are simultaneously available precisely as counted:
a site contact is bare exactly at an isolate of its row.
No site sees a candidate. No triangle uses two candidates,
and the edges among them are bare. This proves both directions.

Thus a positive full-row count is possible exactly when
$$
 \begin{aligned}
 |R|+u(R)+\alpha(Q[A'(R)])&\le c &&(J(R)=0),\\
 f_*=\min_{J(R)=1}\{c-|R|-u(R)-\alpha(Q[A'(R)])\}&\ge1 .
 \end{aligned}                                                   \tag{2}
$$
The maximum such count is $f_*$. The order gain relative to
$|H|+p$ is $r+f_*-p$. The first test includes selections
that take no sites at all.

## 2. The part paid automatically

Write $q=\alpha(Q)$ and assume $p+t-q>r$. For a clear $R$,
at most $r-u(R)$ owners have a blocked packet. The others
can all be inserted together into $R$ in $H$, preserving
clarity, since $R$ contains no candidate. Hence
$$
 |R|+t-r+u(R)\le c-p,\qquad f_*\ge p+t-r-q .                     \tag{3}
$$
This pays the clear side **regardless of how many contacts
were erased**. Whenever the nonclear test holds, the resulting
order is at least $|H|+p+t-q$. In particular if $|H|=L(c)-p$
where $L(c)$ is maximum order at this cap, and $q<t$, every
choice of retained contacts forces a nonclear violation.

Put $o=\max_E |D\cap N_H[E]|$, zero for no packets. If
$$
                            o+r+q\le p,                           \tag{4}
$$
only the old graph without selected sites needs testing.
Indeed if even one packet is unblocked, dropping its omitted
contacts makes $R$ clear, so $|R|\le c-p+o$. This pays for
all packets plus any candidate selection. A remaining violation
must have $u(R)=0$, $|R|\ge c-q+1$ and
$$
                          |R\cap D|\ge p-q+1 .                    \tag{5}
$$
The last claim follows by dropping $D$ entirely. Thus a
dense set of common tips witnessed in a clear maximum cannot
alone obstruct this operation. The obstruction must also use
an actual large selection on the other side of the deficit
table, with every packet blocked.

All these bounds apply at a smaller cap $c<C$ of a least
failure with $L(c)=M(c)$ by comparison. The recovered order
is compared directly with $M(c)$, without identifying $H$
with a Ramsey extremizer.

## 3. Simultaneous pair changes

Fix disjoint pairs in $B$. For each pair $i$ prescribe a
change: install the pair edge and at each common neighbour
erase one spoke of that pair. Keep all other contacts.
Choose a subset $S$ of these changes. The independent
contact rule then holds for the resulting matching and
isolates.

First assume all erased spokes are originally bare. Then
$\mathcal R$ is precisely the original safe subsets of $W$.
More generally if marked spokes are erased, one may test
on **all** original safe $R\subseteq W$ for sufficiency or
use (1) for the exact surviving family. To compute individual
candidate availability on an originally safe $R$ that no
longer survives, test just the prohibitions involving that
candidate. Loss of triangle support on its contacts depends
only on that candidate's own retained incidences since no
triangle uses two candidates.

Write $A_i(R)$ for the original available endpoints of pair
$i$ and $A'_i(R)$ for those after its prescribed change.
Define
$$
 \begin{aligned}
   \gamma_i(R)&=\mathbf1_{A'_i(R)\ne\varnothing}-|A_i(R)|,\\
   \sigma(R)&=c-|R|-u(R)-|A(R)|.
 \end{aligned}
$$
Here $\sigma(R)\ge0$. In the original graph all of $A(R)$
can accompany $R$. If a packet is available, drop its at
most $p-r$ omissions from this combined selection to obtain
a clear one. This pays for $u(R)\le r$.

The test for $p+g$ sites, $p+g>r$, is
$$
 \boxed{\quad
 \sum_{i\in S}\gamma_i(R)+(p+g-r)J(R)\le\sigma(R)
                    \qquad (R\in\mathcal R).
 \quad}                                                         \tag{6}
$$
Indeed the matching contribution in (1) is exactly
$|A(R)|+\sum_{i\in S}\gamma_i(R)$. No change is priced
against an optimum obtained from another change. For bare
spokes, (6) is an exact binary linear optimization in the
choice of pairs and the integer gain for fixed orientations.
The orientations can also be chosen by giving each pair
mutually exclusive options, one per assignment of its common
tips.

For bare removals a candidate available before remains
individually available. A pair contributes $-1$ when both
were available and $+1$ when neither was available but one
is released. In all other cases it contributes zero. Thus
the bad rows for one pair can be paid by a different pair
in exactly the same row. Under (4) at full order and $q<t$,
failure requires the positive terms to exceed the negative
credits plus $\sigma(R)$ on a single selection satisfying
(5). This does not follow from the number of physical tips.

### Opposing maxima at full order

Suppose $|H|=L(c)-p$, $|B|=t\ge2$ and $o+r+t-1\le p$.
Fix any pair $i,j\in B$ whose common neighbours $U$ are
joined to both by **bare** edges. The other incident edges
can be marked. For each originally safe $R\subseteq W$
with
$$
          J(R)=u(R)=0,\quad |R|+|A(R)|=c,\quad
                        i,j\notin A(R),
$$
take the set $S=R\cap U$. Retain it on list $\mathcal L_i$
if $i$ can be added to $R-S$ in $H$, and analogously for
$j$. Listed sets are nonempty. Every record comes from the
original maximum $R\cup A(R)$ and has $|R\cap D|\ge p$,
by dropping $D$ from that maximum and using
$D\cap B=\varnothing$.

For **every** inclusion-minimal transversal $P$ of
$\mathcal L_i$, some $S_j\in\mathcal L_j$ is contained in $P$.
For each $v\in S_j$ there is $S_i(v)\in\mathcal L_i$ with
$$
                         S_i(v)\cap S_j=\{v\}.                   \tag{7}
$$
The same holds with the roles exchanged. No such assertion
of singleton intersection is made for the entire maxima.

Indeed install $ij$, retaining the spoke to $i$ exactly at
$P$ and to $j$ elsewhere in $U$. Then $q=t-1$, so (3) pays
for a gain of one and (4) leaves only a fully blocked
nonclear violation. By (6) this demands $\sigma(R)=0$ and
a release from a pair with neither endpoint available.
The only erased edges are bare, so release of $i$ requires
a listed set disjoint from $P$, impossible. Release of $j$
requires the asserted subset of $P$. Minimality of $P$
gives the private records meeting $P$ only at $v$, proving
(7). In particular neither list can be empty. By a uniform
random division of $U$, counting distinct sets within each
list, resistance also requires
$$
                 \sum_{S\in\mathcal L_i}2^{-|S|}
               + \sum_{S\in\mathcal L_j}2^{-|S|}\ge1 .
$$
This distinguishes many physical tips from many tips
participating simultaneously in the opposing maxima.

## 4. Dense support, essential individual changes, joint gain

Use $h\ge1$ blocks. Each has two arms with vertices
$b,v,c,d,a$ and $b',v',c',d',a'$, each in the cyclic order
shown (here $c,c'$ are local vertex names). Add the cross edges
$$
                    vv',\quad va',\quad v'a,\quad ad',\quad a'd .
$$
The candidates in the block are $b,c,b',c'$. The arms and
cross edges form a triangle-free core of independence four,
by the two pentagons and the four independent candidates.
Use $B$ for all $t=4h$ candidates.

* Give every candidate a private owner joined to it. Give
  each owner two private leaves in $D$.
* For each of the six noncandidate core vertices per block,
  attach a path of length two, putting only its last vertex
  in $D$. Call the middle vertex a guard.
* For every unordered pair in $B$ add $t$ private common
  tips, each adjacent also to its own personal leaf. Put the
  tips in $D$, their personal leaves outside $D$.

Use no other vertices or edges. Write $z=t\binom t2$.
The graph is connected and triangle-free, and $D$ is
independent. Its cap and clear rank are
$$
                    c_H=18h+z,\qquad c_H-p=10h+z,\qquad p=8h .
$$
Indeed each block contributes at most four core points,
eight from the four owner stars and six from the guard
pairs. Each tip-leaf pair adds at most one. Use all
candidates, owner leaves, guard ends in $D$ and personal
leaves for equality. Outside $D$ use the four owner-candidate
edges and the six matched core-guard edges for the upper
bound per block. All candidates, guards and personal leaves
attain the clear bound.

Use one packet $\{x\}$ at each owner $x$, omitting its two
leaves. The only possible blocker in a clear selection with
$x$ absent is its candidate. Thus $r=4h$, $o=2$.

**Why the earlier operation stalls.** After any deletion of
$y<t$ vertices, every surviving pair of candidates still has
a tip. No new bare edge on them can be added while retaining
the surviving contacts. The displayed clear optimum outside
the deletion still takes every packet and every full site.
Thus $p+y+1$ sites always break the cap, even though that is
just the number needed to gain a vertex. Every selection here
is an independent set. A deletion of size at least $t$ already
exhausts the $t$ possible extra sites of the HeavyWiring bill.

**A single change fails in both orientations.** Try the pair
$b,c$ in one arm. After adding $bc$, its old tip $v$ must
lose at least one of its two spokes. If $vc$ is erased,
$v,a,c$ are independent. If $vb$ is erased, $v,d,b$ are
independent. Either triple can be taken with $b',c'$ in
the opposite arm, giving five core points instead of four.
The upper-bound contributions outside the core can all be
attained as before. In particular the choices at the many
private tips cannot help since the personal leaves are used.
The same holds in the other arm by symmetry. Thus every
single proposed change fails even with no sites selected.

**The two changes together.** Install $bc$ and $b'c'$ in
every block. Erase $vc$ and $v'c'$ and, at every private
tip on an installed pair, erase either one of its spokes.
All other old edges remain. Each changed arm now has a
unique independent triple $v,a,c$ (respectively its primed
copy): without $v$ the other four form a four-cycle, and
with $v$ the available three induce the two-edge path
$a,d,c$. The triple excludes $v',a',d'$ across the block,
leaving at most one of the adjacent $b',c'$. Symmetrically
for the opposite triple. Thus the core bound remains four.
In the row where one arm releases the extra point, the
other loses its two-candidate option. In particular the
old-vertex test holds.

The installed matching has $q=2h$, and $2+4h+2h\le8h$.
Equations (3)–(4) now give $p+2h$ sites at cap $c_H$.
This count is exact: all guards, personal leaves and one
candidate per installed edge can take every site. Starting
with $p$ full sites, the net gain is $2h=t/2$. No common
tip was deleted.

The example is below extremal order. It separates the
specified operations, without asserting optimality over
other openings. The remaining issue is whether at full
order one can force a profitable simultaneous choice in
(6), or use the opposing nonclear witnesses in (5) when
every choice fails. Neither the opening nor the sign of
the simultaneous balance is guaranteed here.

[Checks](tip_transfers.py) compare the formula with direct
safe ranks, test the additive changes and check the block
identities independently.
