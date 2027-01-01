# Splitting disjoint conflict records together

The packing in [SharedCapacity §2](SharedCapacity.md#an-incidence-packing-in-the-original-failure)
pays for a particular opening. Each record supplies four distinct
points partitioned into two safe pairs. Open all quadruples and
install five sites apiece. A site in one pentagon can force a
change of returns along an arbitrarily long chain of other pentagons.
A common exterior deletion pays for all remaining failures.

The order gain is one per quadruple less that deletion. The test
is sufficient. The packing alone does not imply that the test passes.

## 1. Physical extraction

In a four-clique-free graph of safe rank $C$, every neighbourhood
is safe, hence degrees are at most $C$. Safety excludes triangles
and bare edges, with bare meaning without any common neighbour.
In a packing of $N$ records with distinct contact edges every
physical point occurs in at most $C$ records, since every point
is incident to a used contact. After ruling out any $z$ vertices
one can therefore take at least
$$
             \left\lceil (N-Cz)/(6C)\right\rceil
$$
vertex-disjoint records by greed, as each record has at most six
points. This is avoidance with the conflicts frozen in the original
graph. In particular, at a sufficiently large least failure the
earlier theorem gives $\Omega(C/\log\log C)$ records for every
prescribed maximum and partition in its range, even after a small
constant times $C/\log\log C$ exclusions.

In each record choose two exterior vertices $x,y$ with distinct
contact ends $u,v$ in the same part. Such a pair exists by
neighbourhood safety. We get a path $u,x,y,v$ in the original
graph. Both
$$
                    A_i=\{u,y\},\qquad B_i=\{x,v\}
$$
are safe. A diagonal edge would have the intervening path point
as a tip. This works equally for exterior triangles and bare
pairs. The unused points stay in the exterior. We can interchange
the two pairs independently. In what follows $m$ is the number
of quadruples actually used, possibly a subfamily.

### Two safe shores are available at a growing scale

Here is an unconditional supply for the extra condition in §2 at
a least failing cap. For sufficiently large $C$ one can take
$$
                     m=\Omega((C/\log\log C)^{1/3})
$$
with **both** $A=\bigcup A_i$ and $B=\bigcup B_i$ originally
safe. One may first exclude $O(C/\log\log C)$ prescribed vertices
for a sufficiently small constant as above.

Indeed before the contact packing restrict the outsider pool to
points having at most $2C^2/(n-C)=O(\log C)$ neighbours in $T$.
At least half the outsiders remain by the degree sum on $T$.
The proof of [SharedCapacity §2](SharedCapacity.md#an-incidence-packing-in-the-original-failure)
still applies. Its small-request bound remains $o(n)$, the
required incidence count is still $\Omega(n\log C/\log\log C)$,
and we decrease the partition constant $\delta$ if necessary.
The packing is taken afresh in this pool.

Extract physically disjoint records as above. Join two chosen
paths if either has an exterior path point adjacent to a top point
of the other. In every subfamily of size $s$ this gives
$O(s\log C)$ edges by charging the exterior ends. Greedy removal
of a minimum degree vertex and its neighbours leaves a subfamily
of size $p=\Omega(C/(\log C\log\log C))$ with no such contacts.

On the $p$ indices take two graphs, given by adjacency of the
$x_i$ and of the $y_i$ respectively. For $1\le b<C$ let $M(b)$
be maximum triangle-free order at independence at most $b$.
If either graph has a vertex of degree greater than $M(b)$,
its neighbours on that coordinate are originally safe. On the
other coordinate smaller-cap comparison gives an intrinsically
safe set of size at least $b+1$ on those same indices. This is
originally safe as well. Otherwise greedy independence in the
union gives at least $p/(2M(b)+1)$ indices. In particular take
$b$ a small constant times $(p\log p)^{1/3}$ rounded down,
using the [Ramsey bound](RankLoss.md) $M(b)=O(b^2/\log b)$.
Both coordinates are safe together on $\Omega((p\log p)^{1/3})$
indices in either case.

On each shore the top points are safe already, and the only
possible edges between top and exterior are the diagonals within
individual paths. They form a matching of marked edges, so no
mixed forbidden clique exists there. This proves the claim.
The argument establishes simultaneous safety in the original
host, without asserting that all the supporting tips survive an
opening.

## 2. A pentagon and a closure for each origin

Write $A_i=\{a_i^0,a_i^1\}$, $A=\bigcup A_i$, $B=\bigcup B_i$,
and $W=V(G)-(A\cup B)$. In this version require $A,B$ each
originally safe. This is an extra condition on the joint choice.
Use the following cyclic order for block $i$:
$$
               L_i^0,\ L_i^1,\ R_i^0,\ F_i,\ R_i^1 .
$$
The two $L$ sites can each claim their own $a_i^e$, the full
site $F_i$ can claim $A_i$, and either $R$ site can claim $B_i$.
Only a single site's worth is needed from a block having just
one selection, but a selected $R$ can finance two returns.

For every origin $j$, start $D_j=\{j\}$. Add $i$ if **each**
point of $A_i$ has a neighbour in $\bigcup_{k\in D_j}B_k$.
Repeat to stability. Different points can see different blocks.
Join both $R_j$ sites to

* $F_i$ for every $i\in D_j$ or with any $A_i$ contact into that union,
* $L_i^e$ for $i\notin D_j$ if $a_i^e$ has such a contact.

Count an existing edge once. This site graph is triangle-free.
The $R$ sites form an independent set. Among the others only
the two $L$ sites of one block are adjacent, and no $R$ sees both
by stability and the internal pentagon rule.

## 3. A common deletion of bounded-size obstructions

Give each site $s$ a row $J_s\subseteq W$. All tests use the
original graph. A safe $S\subseteq W$ passes $s$ if it contains
no isolate of $G[J_s]$ and no whole edge of $G[J_s]$. For a shore
$P=A,B$ put
$$
               P(S)=\{p\in P:S+p\text{ originally safe}\}.
$$
Make one obstruction list on $W$.

1. List original conflicts contained in a row and singleton
   intersections (one singleton per common point) of rows at
   adjacent sites.
2. Require $S\cup P(S)$ safe for each shore. Require a pass at
   $L_i^e,F_i,R_i^e$ to imply respectively
   $a_i^e\in A(S)$, $A_i\subseteq A(S)$, $B_i\subseteq B(S)$.
3. For $i\in D_j-\{j\}$, if $S$ passes an $R_j$ site and an
   $L_i$ site then require $B_i\cap B(S)\ne\varnothing$.
   The point used on a switch can depend on $S$.

For 2 and 3 list violating originally safe $S$ of size at most
**four**. This suffices even though later we use arbitrary $S$.
Indeed passes persist on restriction. Failure of a single point
uses at most two exterior points of one forbidden clique, so
failure of both alternatives uses at most four. A shore failure
has a forbidden clique using two individually available points
and one exterior point, since the shore itself is safe. Both
remain available on restriction. Thus these lists have no empty
member and their meaning survives any common deletion. One may
also impose 3 only for nonadjacent site pairs.

**Order theorem.** For any transversal $Z$ of the combined list,
keep $G[W-Z]$, install the site graph and join each site to
$J_s-Z$. This attains cap at most $C$ and order
$$
                           n+m-|Z|.                                \tag{1}
$$

Indeed surviving rows are originally safe, adjacent rows disjoint.
No four-clique is created and all site edges are bare. No original
bare exterior edge acquires a tip. Thus an output safe set gives
an originally safe exterior $S$ passing each selected site.
In particular every surviving original row isolate is still a bare
contact. We may ignore additional isolates.

Let $J$ index blocks with a selected $R$, and use
$D=\bigcup_{j\in J}D_j$. In blocks of $J$ return as many points
of $B_i$ as sites selected, at most two by the pentagon. In
$D-J$ there is no selected $F$, and at most one $L$ can occur.
If needed use 3 with an origin reaching the block to return one
available $B_i$ point. All these returns coexist by 2.

Outside $D$ no $R$ occurs. When $F_i$ occurs take the requisite
number from $A_i$, otherwise return the selected singleton if
present. These returns coexist by 2. Moreover **none** of them
sees any of the used $B$ points. A contact into some $B_k$ for
$k\in D_j$ would have barred the corresponding full or singleton
site at origin $j$. Therefore no mixed forbidden clique occurs.
Together with $S$ this gives a single original safe set of the
output size. The decoding holds also for $J$ empty. Counting
five sites against four removed points proves (1).

In a maximum-order failure every such choice requires cover
number at least $m$. Hence any maximal disjoint packing of the
listed obstructions has at least $\lceil m/4\rceil$ members
because its union is a cover. These witnesses are wholly outside
**all** opened records' quadruples. In particular §1 forces
$\Omega((C/\log\log C)^{1/3})$ disjoint exterior obstructions
for every row assignment on the supplied family. This conclusion allows repeated use of the same
physical support in many tests before taking the cover.

### A contact-only version

One can ensure every obstruction is made out of actual exterior
neighbours, with at most **three** points. Use the following
specific rows. For $L_i^e$ take the exterior neighbourhood of
$a_i^e$, for $F_i$ that of $A_i$. For each $R_j$ take the union
of the exterior neighbourhoods of $B_j$ and of **one** designated
point of each $B_i$ with $i\in D_j-\{j\}$. Choices can vary
between origins. These are the points requested by each site.

Keep list 1. Add the following to it.

* List any exterior tip of an edge internal to $A$ or internal
  to $B$ as a singleton.
* In each row list each row edge touching an original bare
  neighbour of a point requested by that site.

After hitting this list, surviving rows are safe and disjoint
at site edges. Every surviving bare neighbour of a requested
point is isolated in that site's surviving row. A triangle
blocking a requested point by two exterior vertices would use
an edge in that row. Hence a selected site releases all its
requested points, including each designated switch. Two returned
points of a shore cannot conflict through a selected exterior
tip by the singleton test. The proof of (1) now applies directly,
using the surviving rows. This version can exploit new isolates
and can also overcharge by requiring a fixed switch.

Thus even after the collective opening, **every** designation
forces at least $\lceil m/3\rceil$ disjoint exterior obstructions
from this contact-only list at maximum order. A point appearing
in arbitrarily many rows is still paid for just once.

## 4. Why opening together matters

Take $m\ge2$ paths $u_i,x_i,y_i,v_i$. Between different blocks
join every $u_i$ to $x_j$ and every $y_i$ to both $x_j,v_j$.
Add a common point $b$ adjacent to every $x_i$. At each of
$u_i,y_i,v_i$ add its own private neighbour. Give each private
neighbour and $b$ a fresh leaf. There are no other edges.

This bipartite host has a perfect matching using the outer two
edges of each path and the new leaf edges. A maximum $T$ takes
all $u_i,v_i$ and all fresh leaves. Thus $C=5m+1$, $n=2C$.
The middle edges with the path contacts are disjoint records
even in the one-part partition.

Use the indicated $A_i,B_i$. Take the two private neighbours
on the $A_i$ side as the respective singleton rows and their
union at $F_i$. Take $b$ and the private neighbour of $v_i$
together at each $R_i$. All closures reach all blocks. An
$R$ pass releases $x_i$ in **every** block by excluding $b$.
This proves 3. The other tests follow from independence of the
shores and the displayed exterior neighbourhoods. The gain is
$m$ with no deletion.

In contrast open only block $i$. In a bare host a singleton
row certifying availability must contain every surviving exterior
neighbour of the requested point, by testing its singleton.
The two $L$ rows must be disjoint. With $A_i$ split they would
share every $x_j$ for $j\ne i$, and with $B_i$ split they would
share every $y_j$ for $j\ne i$. Either choice needs at least
$m-1$ deletions and cannot gain. This comparison is for the
stated pentagon test. The example lies below Ramsey order.
The proof does not force a cheap transversal at first-failure order.

[Checks](record_splits.py) exercise the closures, joint decoding,
deletions and direct ranks. No numerical Ramsey threshold is used.
