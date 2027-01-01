# Terminal covers and simultaneous opening of packet seeds

The proposed cover bound works. For one seed even the **exact**
stable-family transversal can equal the vertex-cover number of
an arbitrary triangle-free graph. This persists for a matching
large enough to defeat every optimizing singleton, with no bare
neighbours at any of those seeds. On that same family a common
cover pays at a larger drop. We give a simultaneous sufficient
test that accounts for changes of protected edges between seeds.

## 1. The terminal graph

Use [TargetRows](TargetRows.md) with a safe seed $Y$, individually
excluded points $D$, independent labels $P$ anticomplete to $Y$,
credits $h_i$ and seed deficit allowance $a$. Thus every safe set
through $Y\cup B$, $B\subseteq P$, has size at most
$C-a-\sum_{i\in B}h_i$. Safety in a four-clique-free graph excludes
triangles and bare edges. Put $d=|Y|+a$.

Run the closure on $G-(Y\cup D)$ before any further payment. Let
$F$ consist of the targets (edges tipped by $Y$) in the terminal
triangles, with isolates discarded. Then
$$
          \tau\le {\rm vc}(F),\qquad
          K\le |Y|+|D|+{\rm vc}(F)-\sum_{i\in P}h_i .             \tag{1}
$$
Indeed every stable family after a preliminary deletion was stable
before it, with the same flags on its triangles. A surviving target
triangle therefore uses an edge of $F$. A cover hits all of them
and every vertex of the cover is outside $P$. Rerun the closure
after paying the cover. In particular, for $Y=\{x\}$ the graph $F$
lies in the triangle-free link. With $f=|V(F)|$, one can use
$f-\min\{j:M(j)\ge f\}$ for the cover upper bound, where $M(j)$
is maximum triangle-free order at independence at most $j$.

## 2. Cover once across a choice of seeds

Take independent $J$ of size $m$ with original conditional deficits
$\delta(U)=C-\max_{S\supseteq U,\ S\ {\rm safe}}|S|$ satisfying
$$
                  \delta(U)\ge q|U|-p\quad(U\subseteq J).
$$
Use integers $q\ge1,p\ge0$, for example the
[packet optimum](PacketRank.md). For $1\le s\le m$ with $qs\ge p$
put $d_s=(q+1)s-p$. This is at most $C$ by applying the deficit
bound to an $s$-set itself.

The ordinary singleton runs need not remain valid when other
edges become protected. Use the following modified run for each
$x\in J$. Delete $x$ and its bare neighbours $D_x$. Forbid erasing
**any** edge with a tip in $J$ in the original graph, but defer
only triangles containing an edge tipped by $x$. In the implication
rules of [TargetRows §2](TargetRows.md#2-a-polynomial-procedure-with-a-unique-remaining-triangle-family)
this means using all the pins for rejection and only the $x$ flags
to decide which triangles are ordinary. This run is for counting
only. Take $F_x^*$ to be the edges tipped by $x$ in the resulting
terminal triangles. Choose any vertex cover $B_x$ of $F_x^*$,
and write $L_x=D_x\cup B_x$.

**Simultaneous bound.** For every $s$-subset $A$ of $J$ there is
an output of cap at most $C-d_s$ and loss at most
$$
           (q+1)s-qm+\left|\bigcup_{x\in A}L_x\right|.            \tag{2}
$$
For pure singleton tests use (1) without extra pins. In (2) one
can also restrict the pin universe to a prescribed subpool in
which $A$ must lie, leaving the credit on all of $J-A$.

To prove (2), delete $A$ and the indicated union and use the
ordinary TargetRows procedure for $A$. Suppose its terminal family
contains a target triangle with edge tipped by $x\in A$. The family
is present in the input of the modified run for $x$. Within this
family the modified rules have at least the joint pins, at least
the joint implications (fewer deferrals), and no fewer second tips.
Thus every attempted start still fails, including starts elsewhere
in the family. By the same first-loss argument as in TargetRows
the entire family survives the modified run. This contradicts
$B_x$. All $J-A$ survive since $J$ is independent. Their $q$ extra
copies are paid by $\delta(A\cup B)\ge qs-p+q|B|$, proving (2).

This also gives a test without picking $A$ beforehand. For
$r_v=|\{x:v\in L_x\}|$, a strict reduction follows if
$$
 (q+1)s-qm+
 \sum_{v:r_v>0}\left(1-\frac{\binom{m-r_v}{s}}{\binom ms}\right)
                    <\Delta_{d_s}(C)=M(C)-M(C-d_s).              \tag{3}
$$
Average (2) over uniform $A$. No independence of the contact
events or regularity of the Ramsey jumps is needed. In a least
failing graph of order $n>M(C)$ the left side must even be at
least $\Delta_{d_s}(C)+n-M(C)$ by smaller-cap comparison.
If all rows fit in a common set of size $b$, the sum is at most
$b$. In particular when $p=q$, $s=m$, the simple test
$m+b<M((q+1)m-q)$ suffices by disjoint union. This can pay even
when the common cover costs more than the entire singleton jump
plus all singleton credits.

## 3. Why triangle-freeness alone cannot improve (1)

Here is a fixed building block with a paper proof of stability.
On residues modulo 17 join differences $\pm1,\pm2,\pm4,\pm8$.
Every link is an eight-cycle with opposite chords, seen at zero
in the order $1,2,4,8,16,15,13,9$. In particular there is no
four-clique and every edge has three tips. Protect just one edge
$ab$. All triangles form a stable family.

Indeed at an endpoint omit the pinned neighbour from the link,
at a tip omit the edge $ab$, and elsewhere use the full link.
What remains is connected and contains an odd cycle. For a vertex
deletion the seven-vertex path retains a chord at distance four.
For a cycle-edge deletion use the eight-vertex path, and for a
chord deletion use a remaining chord. Every remaining link edge
is ordinary with a second tip. Starting an erasure at any unpinned
spoke propagates alternating states along every walk here, forcing
both states by odd parity.

Take any triangle-free graph $F_0$ without isolates. Glue a private
block along each edge, identifying only its two ends with that
edge. Join a seed $x$ to all vertices of $F_0$ and no others.
There are no triangles mixing private interiors, and no four-clique.
After deleting $x$ every block is stable on its own, with its one
target, and the terminal target graph is precisely $F_0$.
Any successful deletion must hit each whole block. Replacing each
deleted private point by either endpoint of its block produces a
cover at no higher cost. Thus $\tau={\rm vc}(F_0)$.
This also works with any number of independent seeds having that
same neighbourhood, opening one or more. This is a statement
about the procedure, not about all possible graph reductions.

## 4. Failure for every optimizing singleton, followed by strict payment

Take $F_0$ to be a matching of $b$ edges, with all $m\ge3$
independent labels $J$ joined to every endpoint. Add the following
private vertices for each $i\in J$, in $q+1$ separate copies.
Use a path $u-z-w-v$. Join $u,z$ to every label except $i$,
and $w,v$ to $i$. There are no other contacts. Optionally take
a disjoint triangle-free extremizer of cap $c$.
The only triangles on a path are the two types on $uz$ and $wv$
with their prescribed labels. No label has a bare neighbour.
The joint neighbourhood rule still excludes four-cliques.

Write $\rho$ for the fixed block's safe rank. It has a maximum
avoiding the pair $ab$ (not taking both). Indeed a maximum omits
some vertex, and translations move that omission to $a$.
The block hence contributes $\rho$ with any prescribed labels.
A path contributes at most three since $zw$ is bare. With only
$i$ selected take $u,z,v$, and with only other labels selected
take $u,w,v$. With both kinds take $u,v$, now optimal since
$uz,wv$ are both forbidden. With no label take three.
Thus
$$
 C=c+\rho b+3(q+1)m+1,\qquad
 \delta(U)=
 \begin{cases}
 0& |U|\le1,\\
 q|U|+1& |U|\ge2 .
 \end{cases}
$$
For the second line prescribing exactly $k\ge2$ labels costs
$(q+1)k$ path points against $k$ labels, compared with the
singleton maximum. Consequently **only singletons** maximize
$q|U|-\delta(U)$, with $p=q$.

One can even arrange that every vertex lies in a maximum.
For the optional extremizer minimize edges, so each edge deletion
gives an independent $(c+1)$-set containing both endpoints and
either endpoint can be kept in a maximum. Isolates are automatic.
On each path the displayed singleton choices cover all vertices.
In the residue block fix any vertex $v$ and a maximum through it
by translation. This maximum misses a neighbour of $v$, since the
link has edges. It also misses a nonneighbour since the nonneighbours
contain a triangle (at zero take $3,5,7$). Multiplication about $v$
by powers of two acts transitively on each of these two orbits.
We can therefore omit a specified endpoint of $ab$ different
from $v$ while retaining $v$. The resulting choices extend with a
singleton label as above.

For each singleton the matching remains stable. No path target
survives even the modified run. If a path base still has a tip
and is a target, start at that tip on a spoke to the base.
The spoke is not pinned, the only triangle using it is deferred,
and no implication is required. Thus $L_x$ can be the same $b$
chosen endpoints for every label, and (1) has exact transversal
cost $b$. Even allowing arbitrary nonnegative additive credits
on the remaining packet, their sum is at most $\delta(J)=qm+1$.
The singleton loss is therefore at least $b-qm$.

**Exact price separation.** Let $N$ grow, put
$b=\lfloor N/(\log N)^{1/3}\rfloor$,
$q=\lfloor\log N/\log\log N\rfloor$,
$m=\lfloor b/(4q)\rfloor$. Take $N\le C\le2N$ and choose $c$
by the displayed cap formula. We can simultaneously arrange
$\Delta_1(C)=O(N/\log N)$ and
$\Delta_{r}(C)=o(M(C))$ for $r=\rho b+3(q+1)m+1$.
Indeed the mean of $\Delta_j(C)$ is at most $jM(2N)/N$ by
telescoping, so take both within four times their bounds and use
[classical Ramsey growth](LayeredRecovery.md). Then $b-qm$
exceeds $\Delta_1(C)$, whereas (2) at $s=m$ costs only $m+b$
and $d_m=(q+1)m-q=\Theta(b)$. In particular
$$
             m+b < M(d_m)\le\Delta_{d_m}(C)
$$
for all sufficiently large parameters. This is a smaller-cap
graph on the **same input**. The contact union is paid once.

The order is $M(c)+O(r)$ and approaches $M(C)$ in ratio from
below since $M(r)\gg r$. These graphs have cheap separations and
are not first failures. The example tests packet optimality,
not all regional hypotheses of PacketOwners. It rules out
bounding the singleton bill from triangle-freeness and packet
optimality alone. The outstanding question is whether one can
force (1) or a joint saving such as (2) at actual first-failure
order when ownership is dispersed.

[Checks](terminal_covers.py) verify the local block, glued examples,
packet paths and simultaneous domination on small graphs.
