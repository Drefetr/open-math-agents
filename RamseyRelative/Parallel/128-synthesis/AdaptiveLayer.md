# Paying with different layer points on different selections

[LayerRetention](LayerRetention.md) chooses a fixed set of slots
to put back. Even one such slot can cost more in bare neighbours
than the entire Ramsey budget. Here the output keeps **every**
slot. A graph on their replacement sites and a return through
the original triangles pay jointly. The two terms can take turns
paying on different selections of one output.

At a least failure this forces a common exterior selection with
two simultaneous properties. It must block almost a vertex cover
of the site graph by actual one-slot conflicts. Also, every
independent part of the blocked region in the graph of activated
triangles must have nearly distinct blockers on that very selection.
At depth one we obtain an original maximum and exact cover.

## 1. Two conditional ranks

Use one four-clique-free graph $G$ of order $n$ and safe rank $C$.
Safety excludes bare edges and triangles. Let $P$ be any originally
safe layer, $Z$ a common deletion off $P$ of size $z$, and $V$
the rest. Freeze original conflicts in $G$ for the comparison.
Build a graph $L$ on $V$ and one site per $i\in P$, initially
with no edges between sites. Write $H=L[V]$ and $R_i$ for the
exterior row of site $i$. Require $L$ four-clique-free.
For every $T\subseteq V$ safe **in $L$**, require $T$ originally
safe. In particular old edges supported only by sites must be
tested with those supports present.

For each such $T$ use the following sets and graphs.

* $A=A(T)$ consists of slots $i$ individually safe with $T$ in $G$.
* On $P$ draw $F_T$ with edge $ij$ if $ijx$ is an original
  triangle with $x\in T$. This is triangle-free by layer safety.
* $J=J(T)$ consists of sites individually safe with $T$ in $L$.

Require
$$
              J\subseteq A,\qquad
              F_T\text{ has no edge from }J\text{ to }A
              \text{ or within }J.                              \tag{1}
$$
This includes arbitrary one-slot constraints. For example, use
an exterior $H\subseteq G[V]$ successfully cleared as in
[LayerRetention §1](LayerRetention.md), protecting every edge
tipped by $P$. Give each site its full row of tips on two-slot
triangles together with **all its original bare neighbours in
$V$**. If the full tip row is independent in $H$, so is the
combined row, since a bare neighbour cannot see another neighbour
of the same slot. All row contacts are bare. This gives (1)
without deleting a single bare neighbour. In this case $P-A$
is exactly the set hit by original bare contacts from $T$.

There is also an uncleared version. Use $H=G[V]$ and take the
full original exterior neighbourhood at each site. If every tip
of a two-slot triangle is isolated in the exterior row of each
of its two slots, (1) holds. One-slot triangles remain intact,
and the indicated isolated contacts become bare. More generally
the hypotheses can be checked on sets $T$ of size at most three.
Original unsafety inside $V$ has such a witness. A failed
individual implication uses at most two exterior points, and
an offending activated edge needs only its tip, by heredity.

Now install any triangle-free graph $Q$ on the sites, with
disjoint rows across every edge. Call the result $L_Q$.
All new edges are bare and no old status changes. For fixed
$T$, the largest original completion within $P$ and the largest
site completion in $L_Q$ have sizes respectively
$$
        \alpha(F_T[A])=|J|+\alpha(F_T[A-J]),\qquad
        \alpha(Q[J]).
$$
Indeed three layer points cannot conflict, and all two-slot
constraints are recorded on the original side. On the output
side only the edges of $Q$ constrain pairs of sites. In (1)
the points of $J$ are isolated in $F_T[A]$.

Thus the **exact gain** in passing back to the best original
completion is
$$
        g(T)=\tau(Q[J])+\alpha(F_T[A-J]),                         \tag{2}
$$
where $\tau$ is vertex cover number. The first term pays for
missing sites from $J$. The second pays for slots individually
available in the original graph although their sites cannot
be used. One may take all of $J$ and the indicated independent
set simultaneously, keeping $T$ unchanged.

For $1\le d\le C$ it suffices to have $g(T)\ge d$ whenever
$|T|+\alpha(Q[J])>C-d$. The resulting graph has rank at most
$C-d$ and order $n-z$. In particular $z\le\Delta_d(C)$ pays
at a least failure, where $M$ is triangle-free Ramsey order
and $\Delta_d(C)=M(C)-M(C-d)$. This is a sufficient comparison.
The original optimum for a given $T$ may itself fall below $C$.

## 2. A compulsory cover on one actual exterior selection

Assume $n>M(C)$ at a least failing cap. Prescribe any additional
vetoes $Y\subseteq V$ and $D\subseteq P$ with
$$
               z+|Y|+|D|<n-M(C-d).
$$
On deleting those points of $L_Q$, smaller-cap comparison gives
a safe set of size at least $C-d+1$. It remains safe in $L_Q$.
Let $T$ be its exterior part and optimize the site part avoiding
$D$. Put
$$
 B=P-A,\quad E=A-J,\qquad
 t=|J\cap D|+\tau(Q[J-D]),\qquad
 l=C-|T|-|J|.
$$
Then all of the following hold on this one $T$ avoiding $Y$:
$$
 \alpha(F_T[E])\le l\le d-1-t,\qquad
 |E|\le M(l),\qquad
 |B|\ge \tau(Q)-t-M(l).                                         \tag{3}
$$
Indeed the optimized site count is $|J|-t$, while the original
completion uses $|J|+\alpha(F_T[E])$. The size bound follows
from triangle-freeness. The complement of a maximum independent
set of $Q[J-D]$ in $P$ covers $Q$ and has size $|B|+|E|+t$.
In particular at $d=1$, $E$ is empty and $B$ covers $Q$ and
contains $D$. The set $T\cup J$ is an actual original maximum.
In the cleared construction **every slot hit by an active tip
must then also have a bare blocker on this maximum**.

There is a simultaneous matching requirement. For each $i\in B$
list the exterior parts of all original forbidden cliques inside
$T+i$ containing $i$. Pick any one point per listed blocker,
and join $i$ to all its picks. For every $X\subseteq B$,
$$
                    \alpha(F_T[X])\le l+|N(X)|.                  \tag{4}
$$
To justify (4) one needs $J$ isolated also from the slots of
$X$ that become available after removing $N(X)$. This follows
from (1) applied to $T-N(X)$: the old sites $J$ remain usable,
all of $X$ are individually available, and the new activation
graph is contained in $F_T$. Thus keep $J$ and add the independent
part of $X$ after these omissions. Comparing with $C$ proves (4).
By Hall with $l$ dummy points, every independent part of $B$
in $F_T$ matches into $T$ except for at most $l$ points, for
every projection. Matchings for different parts may differ.

For example, if the rows are pairwise disjoint, take a triangle-free
$Q$ on $m=|P|$ vertices of independence at most
$\rho(m)=\min\{a:M(a)\ge m\}$ by restriction. At depth one the
same $T$ blocks at least $m-\rho(m)$ slots individually, with
(4) and no slack. If $z=0$, this persists after any exterior
veto of size at most $\Delta_1(C)$, with $T$ allowed to change.
For general rows only edges of $Q$ require disjointness.

## 3. A funded family where both terms are necessary

Use six layer points $a,b,c,d,k,l$ with just edge $cd$. The
eight exterior labels are $A,A',B,K,K',L,y,z$. Their only mutual
edges join all of $K,K',L$ to both $y,z$. Use these crossing
neighbourhoods:
$$
 a:A,A',\quad b:B,\quad k:K,K',\quad l:L,\quad
 c:A,A',B,y,\quad d:A,A',B,z .
$$
The only triangles are on $cd$ and one of $A,A',B$. Delete
$cd$ to obtain $L$ in the construction (the graph name is
distinct from the label $L$). Install $Q=\{ab,kl\}$. All rows
are independent and the required rows are disjoint across
these two edges. Both graphs have the same order.

Every exterior selection gains at least one. If either site
edge lies in $J$, use the cover term. Otherwise some label from
$A,A',B$ and some label from $K,K',L$ occur. The latter excludes
both $y,z$. Thus $c,d$ are available originally but their sites
are both blocked, and either slot returns. The empty exterior
has zero second term. Choosing $A,K$ has zero first term.

The original rank is seven. To see the upper bound, with none
of $A,A',B$ one gets at most two points from $a,b$, at most
three from $k,l,K,K',L$, and at most two from $c,d,y,z$.
With some of $A,A',B$ one gets at most three from them and
$a,b$, and at most one of $c,d$. If $y$ or $z$ occurs the
total from $k,l,y,z,c,d$ is at most four, since $K,K',L$ are
excluded and $y,z$ block $c,d$ respectively. Otherwise the
same four bound follows from the previous three bound.
Deleting $cd$ alone still permits $a,b,c,d,K,K',L$.
Installing $Q$ alone in the original still permits
$A,A',B,K,K',L,c$. Each operation alone therefore retains
rank seven. Jointly the rank is six, attained by all eight
exterior labels except $y,z$.

For arbitrary $r\ge1$ replace each exterior label by $r$
independent twins with complete adjacency over old edges.
Give that class $r-1$ private independent points seeing just
the whole class. In all four graphs this adds exactly $8(r-1)$
to the rank. A touched class contributes at most $r$ and
excludes its private points. An untouched one gives at most
$r-1$. Projection onto the touched classes preserves safety
since no new triangle uses a private point. Conversely take
all twins of selected labels and all private points of the
other classes. The proof of (2) continues to work on touched
labels, ignoring private points. Each slot has at least $r$
original bare neighbours. Returning even one prescribed slot
against **every** surviving exterior singleton therefore needs
at least $r$ vertex deletions if the singleton itself must be
kept in the comparison.

Take $h$ disjoint modules. The same-order reduction drops rank
by $h$. One can have $r>\Delta_h(C)$ while approaching Ramsey
order in ratio. For large $N$ put $h=\lfloor(\log N)^{1/8}\rfloor$,
$r=\lfloor N/(\log N)^{1/2}\rfloor$ and $s=h(8r-1)=o(N)$.
For $N\le C\le2N$ the mean of $\Delta_j(C)$ is at most
$jM(2N)/N$ by telescoping for $j=h,s$. Choose one $C$ within
four times both bounds. By [classical Ramsey growth](RankLoss.md)
we have $\Delta_h(C)=O(hN/\log N)=o(r)$ and
$\Delta_s(C)=o(M(C))$. Pad with a disjoint triangle-free
extremizer at cap $C-s$. The input has rank $C$, order
$M(C-s)+O(s)$ and lies below $M(C)$ since $M(s)$ grows
superlinearly. The gain is on one fixed opening and uses no
additional deletion. This does not exclude other reductions
on the same controls.

[Checks](adaptive_layer.py) test the conditional formula, veto
accounting and projections, and the two operations separately.
The unresolved question is how to force a profitable choice
of rows and site graph, or contradict the simultaneous blocker
conditions, at actual first-failure order.
