# One selection pays for all the missed tests

[LocalisedMaxima](LocalisedMaxima.md) concerns size-$c$ witnesses
through individual centres. Here we move to the opposite end of
the price interval. We force **one** selection avoiding the whole
row and all centres. Its deficit below the avoidance optimum and
its number of failed tests share one budget. This works with
arbitrary overlap of the centre neighbourhoods.

## 1. Independent sites with different withdrawals

Take a four-clique-free graph $B$ at safe cap $c$. Safety forbids
triangles and bare edges, with supports frozen in $B$. Use the
order allowance $k=L(c)-|B|$, with $L(c)$ the maximum order at
this cap, equal to the triangle-free Ramsey order $M(c)$ below
the first failure. We give the original marked hub version in §4.

Take disjoint sets $I,P$ with independent union. Put
$$
 a=c-\max\{|T|:T\text{ safe in }B,\ T\cap I=\varnothing\}>0,
 \qquad s=k-a.
$$
Adding $a$ independent sites on $I$ gives $s\ge0$. We call
$P$ the centres. Choose $t\le a$ tests. Test $j$ consists of
a safe row $X_j$ outside $I$ and a withdrawal $D_j\subseteq I$
such that $X_j$ is anticomplete to $I-D_j$. In particular take
$D_j=N_B(X_j)\cap I$. A set passes $X_j$ if it misses all
isolates in $B[X_j]$ and takes no edge of $B[X_j]$.
Require
$$
 \left|\bigcap_{j\in U}D_j\right|\le a-|U|
                  \qquad(\varnothing\ne U\subseteq [t]).       \tag{1}
$$
For example $|D_j|\le a-t$ suffices. Tests may repeat when
(1) permits. Let $b(T)$ count failed tests with multiplicity.

**Common selection theorem.** There is a safe $T$ in $B$ with
$$
 T\cap(I\cup P)=\varnothing,\qquad
 \boxed{\quad e(T)+b(T)\le s,\quad e(T)=c-a-|T|.\quad}           \tag{2}
$$
Thus at $k=a$ one maximum avoiding $I$ also misses all centres
and passes **all** tests. This is a conditional maximum of size
$c-a$. It is not asserted to have size $c$.

**Proof and construction.** Install $k+1$ mutually nonadjacent
sites. Give $t$ of them rows $(I-D_j)\cup X_j$, and the other
$k+1-t$ the row $I\cup P$. Every row is triangle-free, and no
old bare pair receives a tip. Hence the output is four-clique-free
and its safe sets have old part safe in $B$. The new contacts to
retained points of $I$ are bare. Each selected test site enforces
its test exactly on the old part.

A selection using only test sites indexed by nonempty $U$
can keep at most $|\bigcap_{j\in U}D_j|$ old points of $I$.
Removing these leaves at most $c-a$ old points. Thus (1)
excludes an excess. Every excess must use a full site, forcing
avoidance of $I\cup P$. With this avoidance the old part $T$
can take exactly $k+1-b(T)$ sites at most, and can take all
of those simultaneously. This exceeds $c$ precisely when (2)
holds. The order $L(c)+1$ forces the assertion. Conversely a
failure of (2) directly installs $k+1$ sites at unchanged cap.

The proof also permits any $k\ge a$ as a proposed recovery
budget. Without extremal order it gives the same equivalence
between (2) and an excess for that particular output.

## 2. A simultaneous matching of actual blockers

Assign each test to one centre, allowing several or none per
centre. A blocker at $i\in P$ is a bare neighbour singleton or
the opposite pair of a triangle through $i$. We need only
blockers outside $I\cup P$. Call one tested if some test
assigned to $i$ excludes it by an isolate or an internal edge.
Choose $H_i$ meeting every untested blocker at $i$.

For the **same** $T$ of (2), at least $|P|-s$ distinct centres
can be matched to distinct points of $T$ in their respective
$H_i$, each on a blocker entirely in $T$. The choices may be
restricted to any one projection per untested blocker into $H_i$.

Indeed discard centres with failed tests, losing at most $b(T)$.
Project every actual blocker of every remaining centre as stated.
For any subset $Q$ of remaining centres, let $Z$ be their union
of projected points. Then $(T-Z)\cup Q$ is safe and misses $I$.
Independence prevents any blocker involving two insertions.
Thus $|Z|\ge |Q|-e(T)$. Hall with $e(T)$ dummy points proves
the matching, as $b(T)+e(T)\le s$.

In particular **if $|P|>s$ and all blockers can be tested,
the construction gains order**. No disjointness of different
$N_B(i)$ is needed. In the opposite direction, if each test
is repeated $s+1$ times within (1), none can fail even once.
This can force actual common inclusions too. For $s=0$, take
an additional group of vertices outside $I\cup P$ and test
all their blockers outside $I$ without forbidding the vertices
themselves. Each must belong to $T$, since a missing one could
join $T$ while avoiding $I$. Unlike a sequence of separate
individual witnesses, these requirements coexist.

## 3. A quantitative contact test

For $y$ outside $I$ write $w(y)=|N_B(y)\cap I|$. For a centre
$i$ let $U_i=N_B(i)-(I\cup P)$. With one test $X_i=U_i$ all
its relevant blockers are tested. Thus for any $s+1\le a$
centres it is impossible that all have
$|N_B(U_i)\cap I|\le a-s-1$.

Splitting a row can reach a different scale. Fix integers
$1\le t<a$, $h=a-t$. At each centre take the light part
$V_i=\{y\in U_i:w(y)\le h\}$. Properly colour $B[V_i]$ using
$r_i$ nonempty colours (zero for the empty graph). Within
each colour pack vertices in any order into consecutive lists
of total weight at most $h$, starting a new list only on overflow.
Each pair of consecutive lists in that colour has combined
weight greater than $h$. Thus the total list count is at most
$$
             \sum_{i\in P}\left(r_i+
                          \frac{2}{h}\sum_{y\in V_i}w(y)\right).   \tag{3}
$$
If this is at most $t$, use the lists as independent tests.
All blockers touching a light point are tested. Section 2
gives at least $|P|-s$ distinct selected neighbours, each
with **more than $h$ contacts to $I$**, on actual blockers
in one selection avoiding both $I$ and $P$.

For example at $k=a\ge2$ take $t=\lfloor a/2\rfloor$ and
one centre $i$ anticomplete to $I$. If $r_i\le t/2$, then
either it has a neighbour with more than $h$ contacts into $I$
or there are more than $ht/4$ two-edge paths from $i$ into
$I$. Indeed otherwise (3) fits and the required heavy endpoint
does not exist. In a triangle-free host $r_i\le1$.
The count concerns paths, not distinct endpoints. A common
heavy neighbour alone cannot pay for several matched centres.

## 4. The original hub can pay some of the bill

Use the same maximum-order graph and nonempty ordered hub cut
$h_0,Q,Y,A$ of [JointCutCredit](JointCutCredit.md), including
its adjustment for newly bare starts. Put $B=G-Y$, $c=C$,
and now set
$$
                     k=|Y|+|A|-|Q|.
$$
Require $I,P,X_j$ to avoid $h_0,Q$ and use independent $X_j$.
Compute all prices, neighbourhoods and tests in $B$ before
deleting $A$. The single-row case of JointCutCredit gives
$a\le k$. Then (2) holds with $T$ **also avoiding $A$**.

Indeed perform the ordered construction and install the
$k+1$ sites with $A$ removed from their rows and no contacts
to ordered sites. The order change is
$|Q|-1-|Y|-|A|+k+1=0$. All the additional edges are bare,
so equality is excluded by the profile argument there if the
cap holds. Project the ordered sites first in an excess. This
preserves size and gives intrinsic safety in $B$. No projected
label belongs to a site row, and deleted points are absent.
The same count as in §1 gives (2). For §2 include in the
untested family any remaining blockers involving projected
labels unless tested. In particular §3 applies directly when
the centres are anticomplete to the hub labels.

## 5. Application inside every maximum-order graph

We can dispense with a pre-existing price hypothesis for a
group of requests admitting a common row. This includes marked
twins, even when deleting all their copies loses triangle support.

Take **any** graph $G$ of order $L(c)$ at cap $c$, and a nonempty
independent set $A$ of $a$ requests. Freeze safety in $G$.
Suppose a safe row $I$ outside $A$ tests every blocker for every
member of $A$. Here and below the blockers of a row are its
isolates as singletons and its internal edges as pairs. A blocker
is tested when it contains a blocker of the testing row.
For example take $I=N_G(A)$ if safe with all original bare
neighbours isolated there. There is no common-neighbourhood
equality requirement. For twins their common neighbourhood
always works.

Take independent $P$ outside $A\cup I$ anticomplete to $I$.
Use $t\le a$ tests $X_j$ outside $A\cup I$ safe in $G$, with
$X_j$ anticomplete to $I-D_j$. For each nonempty $U\subseteq[t]$
let $\mathcal B_U$ be those blockers of $I$ not tested by
**any** of the rows $I-D_j$ with $j\in U$. Require
$$
                         \tau(\mathcal B_U)\le a-|U|,           \tag{4}
$$
where $\tau$ is the minimum number of vertices meeting all the
listed blockers. For independent $I$ this is (1). For marked
rows, $|D_j|\le a-t$ still suffices because $D_j$ alone hits
all blockers missed by its row. Merely taking the intersection
of the withdrawals could miss a pair split across the sites.

**Conclusion.** One original maximum contains all of $A$,
avoids $P$, and its part outside $A$ passes $I$ and every
$X_j$. To prove this, remove $A$ and install the $a+1$ sites
of §1 with the same rows. All row edges were marked in $G$,
so the old part of an excess is safe in $G$ even if some tips
disappeared temporarily. With only test sites $U$ selected,
delete a cover in (4) from the old part. It now passes $I$
and can take all $a$ requests together. This rules out the
excess. With any full site selected the old part already passes
$I$ and misses $P$, so has size at most $c-a$. The forced
excess uses every site and has exactly $c-a$ old points.
Return $A$ to conclude.

For instance fix $v$ outside $A\cup I$ anticomplete to both.
Use $P=\{v\}$. Partition $N_G(v)$ into at most $t$ independent
lists. If each list sees at most $a-t$ points of $I$, it can
serve as $X_j$ by withdrawing those points. The resulting
maximum misses $v$ and all its neighbours, which is impossible.
Thus the quadratic path alternative in §3 applies to this
common row in **the original extremizer**, including when $I$
is marked. Indeed if no point is heavy, the lists constructed
there cover the entire neighbourhood. No simultaneous choice
of independently optimized extremizers is involved.

## 6. A family needing the whole menu

Fix $1\le m\le d$. Take an independent $I$ split into three
parts $I_j$ of size $d$. In each of $m$ gadgets put a centre
$p_l$, a triangle on $z_{l1},z_{l2},z_{l3}$ and three points
$y_{lj}$ each adjacent just to $p_l,z_{lj}$ and all of $I_j$.
There are no other edges. The matching edges $y_{lj}z_{lj}$
are bare. A gadget contributes at most three, since taking
$p_l$ excludes all its $y$ points. Thus $c=3d+3m$, attained
on all of $I$, all centres and two triangle points per gadget.
Avoiding $I$ costs exactly $a=3d$. There is already a common
maximum through every centre with every point of $I$ in
two-step reach from each centre.

Try the proposed budget $k=a+m-1$, without asserting extremality.
Test every singleton $y_{lj}$ with withdrawal $I_j$. The $3m$
tests satisfy (1), since a nonempty intersection requires a
single column and then there are at most $m$ tests in the
subfamily. A selection missing $I$ and all centres contributes
at most two per gadget unless it fails a test in that gadget.
Thus $e+b\ge m$, and each split of equality occurs by taking
two triangle points everywhere and the remaining matching
partner in exactly $b$ gadgets. Section 1 installs $a+m$ sites
at cap $c$. The original full maximum still works.

Replace **any one** test by a full site. Take two triangle
points in each gadget, and in the affected gadget take also
the newly untested $y$, choosing the two other triangle points.
This selection takes all sites and reaches $c+1$. Hence even
one missing test spoils this particular gain. The comparison
is on the same graph, with the same price and order target.
These controls are below maximum order.

[Checks](common_deficit.py) verify the family, all deficit
splits and single-test removals on small instances. The open
issue is to find an affordable menu in a first failure. The
theorem does not guarantee a large common request group, nor
rule out widespread heavy contacts.
