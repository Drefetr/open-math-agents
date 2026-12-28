# No bounded deletion budget for additions inside the boundary

Let $D=\{p,0,1,2,3\}$, with $W=\{0,1,2,3\}$ and shores
$R=\{0,1\},B=\{2,3\}$. The common exterior $P$ consists of
everything outside $D$ and the alternating root $v$. After removing
$v$, allow the following changes on a chosen sign.

* Delete any old edges incident to $D$.
* Add any old pairs **inside** $D$.
* Insert two arbitrary vertices, adjacent or nonadjacent.

**For each integer $t\ge1$ there is a K₄-free host with a prescribed
good signing where the exact minimum number of deletions is $t$ on
each sign.** One added link edge suffices at that cost. With $t=1$
even adding both missing cross pairs without deletions cannot work.
Increasing $t$ rules out any fixed bound on the cost of making a
link addition legal. Nevertheless, **one new boundary-to-exterior
contact and no deletions** suffice on the very same family, on either
sign and for all $t$. Section 7 gives this repair.

The restriction on additions matters. We do not impose any restriction
on how the two fresh vertices meet $P$. We allow no *new* edges
between $D$ and $P$. Also the centres here have no opposite-colour
triangle witnesses of the [partition test](../Alternating/Split.md#3-where-the-two-signs-must-differ).
Their common contacts are all dispensable in that test. They show
that prohibiting even harmless trimming can be costly. They do not
obstruct unrestricted reassignment of rows.

## 1. Two small checks on the same core

Use the 21-vertex graph $F$ of [Deletion §2](../Rewire/Deletion.md#2-a-small-certificate-on-the-two-signs).
Write $F_i$ for $F$ with matching $03,12$ on red and $02,13$ on
blue, respectively. Here two digits denote an edge within $W$.
Use the following sets $L_i$ of edges in $F_i$.

| Sign | $L_i$ |
|---|---|
| Red | $(0,3),(1,2),(0,4),(2,13),(2,15),(3,11),(3,12)$ |
| Blue | $(0,2),(1,3),(0,4),(1,20),(2,13)$ |

The core has $\alpha(F)=7$. On either sign the following hold.

1. Deleting either edge $0$–$18$ or $1$–$18$ from $F_i$ yields an
   independent eight-set even after adding **both** $01$ and $23$.
   Deleting any edge incident to $W$ outside $L_i$ yields an
   independent eight-set even after adding $23$.
2. Every independent set in $F_i-L_i$ misses a seven-set independent
   in $F_i+23$. The 6,605 red and 5,343 blue candidates are tested
   against 92 red and 90 blue sevens respectively. Requiring the
   sevens to omit at least one of $2,3$ is essential to the lift below.

These checks enumerate independent sets by branching on the least
included vertex, discarding that vertex, its neighbours and all
earlier labels. Stopping at any step includes the empty continuation.

## 2. The shared contacts

Use the cross pairs $(0,2),(0,3),(1,2),(1,3)$ in this order. For
each $e=(a,c)$ put $z=c\mathbin{\mathrm{xor}}1$, the other member
of $B$. Create $t$ triples $x,u,y$ for this pair. Add the following
edges to $F$.

* Make each triple a path $x,u,y$. Join $y$ to $z$ and join $x$
  to **all** neighbours of $z$ in $F$.
* Among triples with the same $z$, join every $x$ to every $y$ of
  a different triple. The two possible values of $a$ use the same
  group for this rule.

Call the resulting graph $F^*$. Complete the four cross edges on
$W$ and join each $x$ of pair $e$ to $a,c$ on the sign **missing**
$e$. The four link edges take their usual colours. Call this signed
part $Q$, of order $21+12t$. Its only triangles are $acx$.
Indeed $N_F(2)$ and $N_F(3)$ are disjoint and neither meets any
$N_F(a)$ for $a\in R$. No $x$ sees its own $z$, and an $x$ and
the $y$ of a different triple have no common neighbour. In
particular the paths and the inter-triple edges are bare. Each $x$
is a common exterior contact for exactly the desired pair on its
missing sign. Its only triangle in the final host is $acx$.

Put $s=7+4t$. Then $\alpha(F^*)=s$. In an independent set of
$F^*$, a triple contributes at most one unless both $x,y$ are
taken. For each fixed $z$ at most one triple doubles. In that case
$z$ is absent and all its $F$-neighbours are absent. Project to
$F$ by adjoining $z$ for each doubled group. These added vertices
are independent in $F$. The projection bounds the original size
by $7+4t$, attained using all middle vertices and any seven-set
in $F$.

## 3. Covering the pure maxima

Call a set pure if it misses one shore of $W$. Use the following
six rows in $Q$. At $t=1$ the triples are numbered
$(21,22,23),\ldots,(30,31,32)$ in the pair order above.
For larger $t$ each label of a triple denotes **all** its copies.

| Row | Vertices |
|---:|---|
| 0 | 1,5,8,10,11,15,19,22,25,28,31 |
| 1 | 3,7,9,10,15,18,21,26,27,32 |
| 2 | 0,5,6,14,17,20,23,25,29,31 |
| 3 | 2,4,5,6,11,12,18,22,24,28,30 |
| 4 | 3,6,10,14,16,17,19,21,25,27,31 |
| 5 | 3,7,10,13,15,17,18,21,25,27,31 |

The rows are host-independent, cover $Q$, and each meets $W$ in
exactly one vertex. Each row hits every pure independent $s$-set
of $F^*$. At $t=1$ this is checked on the 1,948 pure independent
eleven-sets. At larger $t$, equality in the projection of §2 requires
every triple to be nonempty. Retain just one copy per pair, taking
a doubled copy wherever one exists. The removed copies all had
size one. This gives a pure independent eleven-set of the first
layer and any row meeting it also meets the original set.
Each row takes exactly one label per triple.
It cannot contain both an $x$ and a $y$ from different copies of
the same original triple. All other potential edges project to
edges at $t=1$, and copies of a single label are nonadjacent.

## 4. Host and exact safe cap

Choose a power of two $m\ge6s$. Add $m$ independent guards indexed
by binary vectors of length $\log_2 m$. Assign one of the six rows
to each guard, each row at least $s$ times, and join that guard to
the assigned vertices. Also add $m-s$ disjoint edges indexed by
distinct nonzero binary linear forms $f$ on the vectors. Join
guard $g$ to endpoint $f(g)$ of each edge. Join $p$ to all the
guards and to $v$. Join $v$ to $W$ with red spokes to $R$ and
blue spokes to $B$. There are no further edges. The only new triangles
are $vac$ for the four cross pairs. Thus the graph is K₄-free,
the signing is good, and $v$ has side degree three on each sign.
Its order and cap are
$$
     N=21+12t+2(m-s)+m+2,\qquad C=m+1 .
$$

For the cap, a safe set through $p$ omits $v$ and the guards, and
takes at most $s$ vertices from $Q$ and $m-s$ from the separate
edges. Off $p$ the contribution of $Q$ and $v$ together is at most
$s+1$. With at least one guard it is at most $s$ by §3, since taking
$v$ forces purity. With $k\ge1$ guards, it therefore suffices that
at least $k-1$ of the forms vary on the chosen vectors. For
$2\le k\le m/2$, at most $m/k$ forms including zero are constant,
since they annihilate a difference span of size at least $k$.
Thus at least $m-s-m/k$ vary, which is at least $k-1$ by checking
the two endpoints of the interval and concavity. For $k>m/2$
all $m-s$ vary. If this falls short of $k-1$ fewer than $s$ guards
are omitted, so each row occurs and $Q$ is unavailable. The cap
then holds as well. All guards together with $v$ attain it.

## 5. Lower bound on deletions

Assume fewer than $t$ old deletions give a repair. No edge from
$p$ to $W$ can be added. Each has at least $s$ common guard
neighbours, each requiring a distinct deleted edge. No missing
cross pair can be added either, because its $t$ shared contacts
each force a distinct deletion. The only possible additions are
$01$ and $23$.

Use $Y$ for the labels outside the **original** closed neighbourhood
of $p$ after removing $v$. Here $Y$ consists of $Q$ and all separate
edges. As no new edge touches $p$, the [smaller necessary extension](../Rewire/Deletion.md#1-a-smaller-graph-that-must-admit-an-extension)
applies unchanged. The edited graph on $Y$ must have rank at most
$m$ and an independent transversal of its $m$-sets.

An independent eight-set as in §1 extends by all $4t$ middle
vertices and one endpoint of each separate edge, exceeding $m$.
Thus both contacts to 18 must remain and $01$ cannot be added.
Now all the required core edges outside $L_i$ must remain too.

Let $S$ be any independent set of the edited graph on $Y$. Its
old core part is independent in $F_i-L_i$, so choose a disjoint
original seven-set $T$ as in §1, independent also after adding $23$.
Extend $T$ by one vertex per triple as follows.

* If $u$ is outside $S$, take $u$.
* Otherwise both $x,y$ are outside $S$ since the two path edges
  are inside $P$. If $z\notin T$, take $y$. If $z\in T$, take $x$.
  Indeed $T$ then misses all of $N_F(z)$ and omits $c$ because
  it omits $23$ as a pair. Where $x$ sees $a$ on this sign,
  $az$ is in the **original** retained matching. Thus $T$ also
  omits $a$ whenever needed.

These choices never take both an $x$ and a $y$ in one group.
Adjoin one endpoint of each separate edge outside $S$. This gives
an independent $m$-set disjoint from $S$, a contradiction.

## 6. Attaining the bound

On a chosen sign, add the missing cross edge with endpoint 1.
First discard its $t$ contacts from 1 to the corresponding centres
$x$. These were all common neighbours of the two endpoints after
removing $v$. The addition is now triangle-free. Every bare edge
was kept. Hence the same numerical safety argument of §4 bounds
independence by $C$ even after trimming. Moreover any independent
$C$-set off $p$ must use both shores, since a pure one could take
$v$ in that argument. Only the other missing pair remains, through 0.

Take any guard $g$ of row 2. It sees 0 and misses both of $B$.
Use adjacent new vertices with neighbourhoods
$N(g)\setminus\{p\}$ and $\{p,2,3\}$. The latter hits all
$C$-sets by the preceding paragraph. A $C$-set missing the former
would omit 0 and hence contain $p$. Swapping $p$ for $g$ gives
a $C$-set missing both $p$ and 0, impossible. The neighbourhoods
are independent and disjoint, proving the repair with $t$ deletions.

## 7. A single contact on the other sign bypasses all the centres

Here is a general sufficient condition with the standard alternating
root. Work on one sign $K=H-v$. Take $g\in N_K(p)$ seeing 1
and missing 2 and 3, and write $S=N_K(g)\setminus\{p\}$.
Each independent $C$-set off $p$ through $g$ must contain 0 and
its missing mate $z$ in $B$. Indeed it misses 1 and must meet both
shores by safe insertion of $v$. Suppose that $x\in P-\{g\}$
belongs to **all** these sets and that $0x$ is absent with no
common neighbour in $K$. Add $0x$, then use adjacent new vertices
with neighbourhoods
$$
                  S,\qquad \{p,2,3\}.
$$
They are independent and disjoint. For the first, if 0 is in $S$
then $x$ cannot be in $S$ since the ends have no common neighbour.
The second meets every maximum. A maximum missing $S$ must either
contain $p$ or contain $g$, since otherwise it could add $g$.
In the former case replace $p$ by $g$. In both cases this gives a
maximum through $g$ off $p$, impossible after the addition.
This is a test using the intersection of labelled traces, with no
requirement that $x$ originally be adjacent to 0 in the host.

**Simultaneous version.** For the retained edge $0c$ collect all
common exterior neighbours of 0 and $c$ on the opposite sign.
These centres are independent even in the host by K₄-freeness.
Discard every centre $x$ admitting a vertex $y$ with $0y,xy$ on
the chosen sign. Such $y$ must be in $P$, since the only retained
link neighbour of 0 is $c$ and $cx$ has the opposite colour.
The discarded centres are exactly those admitting the opposite-sign
triangle pattern at 0, without any trace requirement. All surviving
contacts $0x$ may be added simultaneously. Indeed no individual
addition closes a triangle, and no two centres are adjacent.
The test now requires only that the surviving centres **meet**
every off-$p$ maximum through $g$. The same proof applies since
all such maxima use 0. This can be tested by keeping the labelled
size-$C-2$ exterior traces avoiding the rows of $0,z$ and
containing $g$.

Apply this on either sign of the construction above. Choose a
row-0 guard $g$, and for the **retained** link $0c$ take any of
its centres $x$. Thus $z$ in the test is the same $z$ as in the
triple of $x$. The contacts from $x$ to $0,c$ are marked on the
opposite sign. In the host the only common neighbour of 0 and $x$
is $c$, and $cx$ is absent on this sign. Hence $0x$ is addable.

Any independent $C$-set through $g$ and off $p$ uses **only one**
guard. In fact with $2\le k\le m/2$ the estimate of §4 gives at
least $k$ varying positions since $m\ge6s$. With $m/2<k\le m-s$
all $m-s$ positions vary. In either range this bounds the total
by $s+k+(m-s-k)=m$. With $k>m-s$ all rows occur and the total
is again at most $m$. Thus a maximum through $g$ needs $s$
vertices of $Q$. None of the middle vertices is available by
row 0. A doubled triple would exclude both endpoints in another
triple of its group, as both groups have size $2t\ge2$.
The equality case of §2 forbids an empty triple. Hence each
triple contributes one endpoint. In the chosen triple $z$ excludes
$y$, forcing $x$. This proves the common-point hypothesis and the
repair, retaining the entire common exterior on the chosen sign.

Run `python3 -B RamseyRelative/Shared/restricted.py` from the
repository root. The [replay](restricted.py) uses the standard
library and imports the core data of [resistant.py](../Rewire/resistant.py).
The directed claims for all $t$ use the paper argument above.
This is a family of colourable hosts with prescribed signs.
