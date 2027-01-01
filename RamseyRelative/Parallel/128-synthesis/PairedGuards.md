# Paying for a Ramsey replacement with paired guards

Open the owners as well as the candidates in
[CandidateReset](CandidateReset.md). A replacement site can have
a private partner seeing the rest of the common row. This lets
us spend the **entire order** of a replacement graph in the gain
formula, even if the replacement graph alone recovers only as
many vertices as we opened.

At equal candidate and owner counts, subject to the budgets
below, even **one pair** of owners with separated surviving
links gives a strict order gain. More generally several groups
pay together for a common deletion. The links may contain
arbitrary triangles with their owners.

## 1. A general installation

Work in a four-clique-free host $H$ at safe cap $c$. Safe sets
avoid triangles and bare edges. Take an exterior $W\subseteq V(H)$,
a safe row $D\subseteq W$, and $r$ safe packet rows in $W$.
Use original safety in $H$ throughout the hypotheses. A selection
is compatible with a row if it contains neither an isolate nor
both ends of an edge of the induced row. Write $u(R)$ for the
number of compatible packets, with multiplicity. Clear means
compatible with $D$. Suppose for some integer $h\ge0$
$$
                |R|+u(R)\le c-h
         \quad(R\subseteq W\text{ safe and clear}).                \tag{1}
$$
For each packet, compatibility of a safe $R$ with it must allow
dropping at most $o$ points of $R$ to become clear. Take $o=0$
if there are no packets.

Let $Q$ be a triangle-free graph of order $m\le h$, its vertices
assigned safe rows $J_v\subseteq W$, disjoint across edges.
Assume for every safe $R\subseteq W$
$$
 |R|+\alpha(Q[\{v:R\text{ compatible with }J_v\}])\le c.          \tag{2}
$$
This only tests the replacement sites. Suppose
$$
           m+\max\bigl(o,\max_v |D\cap J_v|\bigr)\le h.           \tag{3}
$$

**Theorem.** Writing $L(c)$ for maximum order at safe cap $c$,
$$
                         L(c)\ge |W|+r+h+m.                       \tag{4}
$$

Keep $H[W]$ and install the packet sites, $h-m$ full sites
with row $D$, and $Q$ with its assigned contacts. For each
$v\in Q$ install one guard with row $D-J_v$ and join it to
$v$. There are no other edges between sites.

Every edge between sites is bare. A triangle meeting a site
uses an edge inside its row, which was already marked in $H$.
No row contains a triangle. Thus no four-clique arises and the
old part $R$ of a safe selection is originally safe, even where
deleting vertices removed tips and installing rows restored some.
A selected site requires compatibility with its row since
isolates give bare contacts. There are at most $m$ points from
the matched site-guard pairs.

* For clear $R$, (1) pays for all possible sites.
* Otherwise there is no full site in the selection. If a
  packet or guard occurs, drop at most $h-m$ old points to
  become clear. For a guard just drop $R\cap D\cap J_v$.
  Every original isolate retained in the guard is still an
  isolate, and every surviving edge of $D$ lies in the guard.
  The compatible packet count can only increase as points
  are dropped. Thus $|R|+u(R)\le c-m$ by (1).
* With only replacement sites use (2).

This proves (4). In particular (3) charges the maximum overlap
of **one** site, even if different sites together see all of $D$.
For a further relaxation one may replace $|D\cap J_v|$ by the
maximum, over safe selections compatible with that guard, of the
minimum number of points to drop to become clear. The same proof
works with $h=m$ and no full sites.

## 2. Opening owners simultaneously

Let $D$ bound clear sets in $H$ by $c-p$. Open disjoint sets
$B,X$ outside $D$, with $X$ independent of size $t$ and $B$
arbitrary. Take $W=V(H)-(X\cup B)$. Assign packets as above to
owners in $X$. For every clear safe $R\subseteq W$, each owner
with no blocked packet must be insertible in $R$ in $H$.
These insertions coexist since $X$ is independent and do not
change clarity. At most $r-u(R)$ owners are lost. Thus (1)
holds with
$$
                          h=p+t-r .
$$
Packets used solely to exclude the owner itself can now be
discarded. Other old packets may be intersected with $W$.
For $R\subseteq W$ compatible with the restricted row, all
original row isolates and edges that could block it are still
tested, so the earlier omission and insertion guarantees persist.
When every remaining owner link lies in independent $D$, no
packets are needed.

Write $A_i=N_H(i)\cap W$ for the surviving links. Arrange the
owners in groups. In each group use a triangle-free graph with
independence number at most the group size and with the group
as independent labels. Keep just the nonlabels for $Q$, taking
disjoint union over the groups. For each remaining vertex $v$
put
$$
                    J_v=\bigcup_{i\sim v,\ i\text{ a label}} A_i .
$$
Require these rows safe, disjoint across edges, and every
original bare neighbour in each contributing link isolated in
the resulting row. A sufficient condition is that within each
group the links are pairwise disjoint and anticomplete.
Different groups have **no** separation requirement.

For any independent selection of usable sites, in each group
at least as many labels are seen as sites chosen, since unseen
labels could join the selection in the label graph. Every seen
owner can be inserted in $R$. Bare blockers were isolated and
triangle blockers give row edges. This proves (2) jointly.
Consequently under (3),
$$
             \boxed{ L(c)\ge |H|+p+m-|B|. }                       \tag{5}
$$
At $|H|=L(c)-p$ this forces $|B|\ge m$. Below a least failing
cap $C$ use $L(c)=M(c)$, the triangle-free order at independence
cap $c$. At $C$ use the actual maximum order.

For group sizes $s_j$ one can take $m=\sum_j(M(s_j)-s_j)$
under the sufficient separation condition, subject to (3).
A maximum independent set gives the labels, since otherwise
an isolate could be added. One may trim nonlabels to fit (3).
In particular any $m$ up to this sum with
$m+\max(o,\max_j|D\cap\bigcup_{i\in j} A_i|)\le h$ works,
where $i\in j$ means membership in group $j$.

### A common deletion and the first obstruction

For singletons use one labelled edge apiece. For each of $a$
disjoint pairs use a pentagon with two nonadjacent labels.
The three rows are the two links and their union. The two
individual sites are adjacent, the union site isolated in $Q$.
Here $m=t+a$. Let $w=\max_i |D\cap A_i|$. It suffices that
$$
                         a+r+\max(o,2w)\le p.                    \tag{6}
$$
Starting with $|B|=t$, one may additionally delete a common
$Y\subseteq W-D$ of size below $a$ to achieve separation in the
pairs. Include it in $B$, restrict the packets, and apply (5).
In particular at full order if (6) holds for $a=1$, **every**
two owners have a shared neighbour in $W$ or an edge between
their links there. These are original length-two or length-three
paths avoiding the entire candidate set internally. A crossing
edge alone is insufficient if the union is safe and all required
bare contacts stay isolated.

This also gives a simultaneous path statement. Fix any pairing
satisfying (6) at full order with $|B|=t$. Take all the indicated
paths for those pairs. If none uses only points of $D$ internally,
their interior sets after removing $D$ have size one or two.
Every transversal has size at least $a$ by the common deletion
test. A maximal disjoint family therefore has at least
$\lceil a/2\rceil$ members, disjoint outside $D$. They need
not belong to different pairs.

## 3. A separation at unchanged cap

Take $t$ divisible by four, $t\ge4$, and $b=5t/4$. Take
independent candidates $B$ of size $b$, independent owners
$X$ of size $t$, and $D$ consisting of a set $U$ of size $b$
and three private leaves per owner. Join $B$ completely to
$U\cup X$ and each owner to its leaves. There are no other
edges. The host is connected and triangle-free. Its cap is
$c=b+3t$ by taking $D$, or taking $B$ and all leaves.
Outside $D$ the rank is $b$, so $p=3t$.

Open $B,X$. Now $W=D$, no packets are needed and
$h=4t$. Pair all owners with pentagons as above. The largest
row has size six and $m=3t/2$, so (3) holds. Formula (5)
gains $t/4$ over $|H|+p$, itself attainable by adding $p$
full sites. Even the underlying replacement sites have
independence number $t$, exactly the owner count.

For an exact comparison keep this same $W,Q$ and its rows.
Without the guards, any number of separate full sites is at
most $c-t$ by the empty exterior selection. This bound is
attained by (2) since a full site forces the exterior empty.
The resulting best order is $|W|+m+c-t$, which falls short
of $|H|+p$ by $t/2$. In fact with guards one may also take
$h=c$ directly in (1), attaining $|W|+m+c$. This comparison
fixes the replacement graph and the permitted full rows.
Other constructions on this low-order host may do better.

The unresolved question is whether maximum order supplies
a sufficiently cheap opening with compatible groups. Neither
separation of surviving links nor the packet budget is automatic.
[Checks](paired_guards.py) recompute physical conflicts and test
the family by factoring over its pentagons.
