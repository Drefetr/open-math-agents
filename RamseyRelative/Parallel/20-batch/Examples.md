# Signed examples with non-leaf boundary vertices

Sections 1–2 specify a modification of
[08 §§4–5](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md).
Sections 3–5 give three alternative prescriptions on the same host.
In every case we choose a sign once, project onto the common exterior
and use both original anchor rows. All optima below fix the internal
site graphs and the stated rows. Cross edges in the lower bounds are
arbitrary subject to triangle-freeness.

## 1. Host and signing

Take $d\ge2$ blocks indexed from zero. Use $\pi(i)=i+1\bmod d$.
The two shore names $R,B$ have bits $0,1$. In block $i$ use
$o_i,p_i,R_{i0},R_{i1},B_{i0},B_{i1}$. Place the bare edge $o_ip_i$,
the four spokes of their shore colours, and all link edges
$R_{ib}B_{ij}$ of colour $1\oplus b\oplus j$. No edges join two
different boundaries. The notation $B$ for the second shore here is
distinct from a whole boundary.

**Cores.** For each $A=R,B$ and $i$, make a disjoint $K_{Ai}$. Write
$a_b=A_{ib}$ and $c_j$ for the opposite-shore vertices in this block.
Use these rules with $s,b\in\{0,1\}$ and $j,k\in\{0,1,2,3\}$.

* Give $h_{sbj}$ the contact $a_b$ in colour $s$. For $j<2$ give it
  $c_j$ in colour $b\oplus j$ and join $h_{s0j},h_{s1j}$ in colour
  $1-s$.
* Pair $h_{0bj}$ with $h_{1,1-b,\bar j}$ by a bare edge, where
  $\bar j=1-j$ for $j<2$ and $j$ otherwise.
* For $\max(j,k)\ge2$ put in $g_{bjk}$ bare to $a_{1-b}$. Join
  $h_{0bj},h_{1bk}$ in colour 0 and join the guard to these two
  vertices in colours 1 and 0 respectively.
* Copy the contacts to $a_b$ to every $A_{\ell b}$ with the same
  marking and colour. Do not copy the contacts to $c_j$.

There are 16 $h$ points and 24 guards. To check the rules, the triangles
through a guard use its two $h$ points. Among $h$ points alone any
triangle would need a same-first-index edge in a small column, whose
ends have no common $h$ neighbour. The triangles on two $h$ points
and a link vertex use either a same-column pair with $c_j$ or a
same-$b$ opposite-state pair with a copy of $a_b$. A triangle with
one core point and two link vertices uses $h_{sbj},a_b,c_j$ with
$j<2$ in the original block. Along with the root triangles this list
exhausts the possibilities. Each has both colours, each marked edge
appears (for an $a$ contact one can use a large opposite column),
and none has a common fourth neighbour. Indeed the two $h$ points
at a guard miss its link neighbour, the endpoints of a same-column
edge have different $a$ contacts, and a same-$b$ pair using a large
column has no common $c$ contact. A specified $a_b,c_j$ pair sees
only the two states of that slot in this core, nonadjacent for
$j<2$. Distinct cores have no edges between them.

**Auxiliary points.** For every pair of $R$ vertices in different
blocks add a separate common neighbour as in 08. Call the set $Z_*$.
Add $e_{ib}$ seeing only $R_{ib}$, a point $q$ seeing every $R_{i0}$,
and $f$ with no contacts yet. All these points are independent and
their specified edges bare. Include them in a set $D$ of auxiliary
vertices. For the finite tests this is all of $D$.

For a live example also include in $D$ the vertices of $d$ disjoint
vertex-minimal K₄-free edge-Ramsey seeds for two triangles, discarding
edges in no triangle as in 08. We use the same seed existence and paid
walk inputs as [08 §4](https://github.com/Drefetr/open-math-agents/blob/dd0059c3ada9317763f59f975de792e24661c448/RamseyRelative/Parallel/08-batch/README.md#4-a-host-with-a-common-exterior-and-genuine-paid-walks).
Only one prescribed signing outside the seeds is needed, so omit the
senders. Set $s=|D|$.

**Neutrals.** In each independent class $N_A$ provide a private point
for every vertex in $D$ and the $d$ opposite-shore cores, joined to
its target. Also provide indexed points for the $2d$ reserved indices
$(i,b)$ and $d$ free labels $0,\ldots,d-1$. Denote the two points
for a free label $\ell$ by $M_\ell$. Every neutral sees one $A$
vertex per block. For $(i,b)$ in block $i$ choose bit $b$. Otherwise
choose the smaller bit missed by the target, taking zero when there
is no target. This is possible since every target sees at most one
link vertex of each shore per block.

Join the two neutral classes completely except for pairs with the same
reserved index, private pairs targeting the same point of $D$, and
**all** pairs of free-label points. In particular the union of any
$M_\ell$ is independent. Finally join every $p_i$ to the private
$N_R$ point $n$ targeting $q$. Then $N_H(p_i)=\{o_i,n\}$ on either
sign. The neutral edges are bare. Before the last joins, a neutral's
target misses its link choices and no adjacent opposite neutral sees
that same target. Opposite neutrals see only opposite-shore links.
The last joins create no triangle since $n$ misses every root and
the $p_i$ are independent. This verifies the ambient marking and
K₄-freeness.

With the seed option, every triangle is in the colourable part or a
single seed. A minimal noncolourable marked witness therefore uses
all vertices of an intact seed and just those vertices. One deletion
makes that seed colourable, with marking retained. A walk deleting
in live minimal witnesses to colourability takes one vertex from
each seed, irrespective of ties. In particular the paid routes of
[the adaptive walk](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
have debt $d$ here, using the same $q_{\rm floor}=20,\ \beta=16$
inputs from [Intrinsic20](../../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean)
as 08. The auxiliary point named $q$ has no role in these parameters.
On each such remainder take the displayed signing and any good
signings within the damaged seeds. We do not require that arbitrary
other terminal signings reproduce the displayed core colours.

## 2. Safe cap and local outside tests

**Core loss.** A safe set takes at most 32 points per core by the
eight bare pairs and 24 guards. If the loss there is $\delta$, at
most $\delta$ of the two $c$ vertices can join it safely. Here is
the argument for $\delta=0,1$. Index each paired slot by its
state-zero endpoint $(b,j)$ and call the chosen first index its
state. An occupied slot in state zero forces state zero in the
occupied slot $(1-b,\bar k)$ when $\max(j,k)\ge2$ and the guard
is present, by the guard triangle. The four large slots form a
bidirected four-cycle, and each small slot attaches in both directions
to both opposite-bit large slots. Removing one arc or one slot leaves
strong connectivity. All occupied slots therefore have the same
state. With no loss each small column has both points creating a
triangle with its $c_j$. Losing one slot can damage at most one such
column. This proves the claim, which is automatic at larger loss.

On sign $\sigma$ the guards and the eight $h_{\sigma bj}$ form an
independent 32-set $K^+_{Ai}$. All are in the union of the two $A$
rows at every block. In this sign $c_j$ has just one contact in
$K^+_{Ai}$, given by $b\oplus j=\sigma$ in column $j$.

Write
$$
 H_* = |N_A|=43d+s,\qquad c=H_*+32d,\qquad C=c+d .
$$
Count the whole ambient host, including seed vertices later deleted.
If both neutral classes occur, at most $2d$ neutrals occur because
the missing bipartite edges consist of isolated pairs and the
free-label rectangle. In this case and with neither class the part
off the boundaries has size at most $64d+s+2d\le c-4d$.
At most five points per old boundary can be used.

Otherwise let $N_A$ be the sole represented class. Each chosen
opposite-core or auxiliary point costs a distinct private neutral.
Let $a_i$ count the loss from 32 on $K_{Ai}$ plus the number of
missing reserved points $(i,0),(i,1)$ of $N_A$. Let $l$ count the
missing free-label points in this class. For the exterior part $I$,
$$
                         |I|+\sum_i a_i+l\le c .                    \tag{6}
$$
Each old boundary contributes at most $1+a_i$. The root pair
contributes at most one, $A$ links cost reserved points and opposite
links cost core losses. This proves the safe cap $C$.
The same bound applies to an original signed exterior trace and
any **old** boundary selections independent with it. Deleted seed
points do not require any private neutral to be removed.

**Check each local exterior first.** On each sign the set
$F_A=N_A\cup\bigcup_i K^+_{Ai}$ has size $c$ and can take all
roots. This attains $C$. For $A=R$ replace $n$ by $q$ in $F_R$,
and for $A=B$ leave $F_B$ alone. Call the results $F'_A$. The swap
is legal because $q$ has no other contact in $F_R$. Both $q$ and
$n$ belong to the $R$ row union at every block. Thus $F'_A$ is
entirely in the $A$ row union at each block and can take **either**
endpoint of each bare root pair, independently of the other choices.
The unswapped $F_R$ shows that the extra contact of $p_i$ is active
on an actual maximum exterior trace.

At $i$ omit its whole boundary. Taking $F'_A$ and one endpoint
per other pair produces tops of size $C-1$ in $J_i$. An independent
set outside the $A$ rows misses at least one endpoint in each such
pair. Choosing those endpoints produces a top avoiding it. Conversely
every other pair $\{o_j,p_j\}$ lies outside the $A$ rows and hits
**every** top. Missing both endpoints would leave at most $C-2$
by (6) and the old link bounds, or by the both/neither estimate.
Thus the minimum bipartite size is two in all four tests, at every
block. This is the non-independent case, well below saturation.
After exposing all boundaries those pair transversals disappear,
and the unchanged $F_A$ already lies entirely inside the projected
shore union.

**Using (6) after exposure.** Only the sole-class case needs work
for new sites, since they contribute at most four per block. Put
$$
        L_i^b=N_H(R_{ib})\cap K_{Bi}.
$$
These two sets are disjoint and independent individually. In the
$B$ region, missing one allows the corresponding original $R$
vertex to join the original core trace independently. Missing both
allows both. The core loss thus pays for each distinct missed bit.
In either region missing $k$ distinct guards of its core costs at
least $k$ by the bare slots. On the $R$ side missing an original
$R$ anchor costs its own reserved point. A missed $M_\ell$ costs
one unit of $l$ regardless of how many blocks miss it. These arguments
use only the trace in the old exterior.

**Scope of the optima.** Even with the extra contact at every $p_i$,
this particular $H$ admits an induced extension by $d$, as in
[Batches §3](../12-synthesis/Batches.md). Give each label one
new vertex with neighbourhood $M_\ell$ and make the new vertices
independent. Each neighbourhood is independent. In (6) the chosen
new vertices cost distinct missing labels, and the both/neither case
has room for $d$ additional vertices since the old signed boundary
contains a matching of size three. Thus even a failure of (9) below
would not imply failure of the comparison. The same extension can
be combined with §3 for $M=\varnothing$, since that batch spends
only the $a_i$ and leaves all $l$ missing labels available. With
four sites per block and $d$ additions the both/neither estimate
still suffices.

Below $G_i^0,G_i^1$ denote the guards $g_{1,2,0},g_{1,2,1}$ of
$K_{Ri}$, each bare to bit zero of every $R$ shore. Let $T_i^*$
be the four guards $g_{0,2,2},g_{0,2,3}$ from both $K_{Ri},K_{Bi}$
(two per core). For each prescription $x,z$ keep the original rows of
the specified $R$ bits. The other rows are written before projection.
The site graph has the eight edges of [§2](README.md#2-two-cross-edges-per-block)
unless otherwise stated.

## 3. Two lost contacts and the minimum number of cross edges

Take $x$ of bit **one**, $z$ of bit zero. For $j=\pi(i)$ prescribe
$$
\begin{aligned}
 Y_i&=\varnothing, &T_i&=T_i^*,\\
 U_i&=L_i^1\cup\{G_i^0,o_j\},&
 W_i&=L_i^0\cup\{G_i^1,p_j\}\cup M,\\
 V_i&=\{g_{0,2,0}\text{ in each of } K_{Ri},K_{Bi}\}.
\end{aligned}                                                       \tag{7}
$$
Here $M=\varnothing$ or $M=M_0$ for **all** blocks. Projection
removes $o_j,p_j$ from $U_i,W_i$ respectively. All rows are
independent by the separated cores and the two old neighbourhoods
at $o_j,p_j$. The label pair misses the core and has no contact
with $p_j$. The guards are distinct, $T_i$ misses $U_i,W_i$,
and $V_i$ misses $U_i,W_i,X'_i$. Indeed the $R$ guard in $V_i$
sees bit one, so it also explains why $xv$ must be deleted for
these rows. Crucially $X_i$ misses $W_h$ for every $h\ne i$.
The latter's guard and possible $N_R$ label see bit zero, and
$L_h^0$ has no $R$ contacts in block $i$.

The charges $a_i$ of (6) pay at least one for availability of
any of $x,z,u,v,w$ and at least two for $t$ or the pairs $xz,zu,uw$.
For $zu$ and $uw$ use distinct bits in the $B$ region. In the $R$
region use a reserved point and a guard, or two different guards.
Thus (2) of the README holds. Also
$$
             |S_i|-a_i\le1\quad\text{unless }S_i=Q:=\{x,z,u,w\},
             \qquad |Q|-a_i\le2\text{ when available}.              \tag{8}
$$
All pairs meet a charged site. Each independent triple contains
$xz,uw$ or $t$, and $Q$ is the only four-set.
This proves each original local solution. If $Q$ is selected, its
two unprojected contacts forbid both $o_j,p_j$, saving the unit
at the old successor. In all other blocks use the old bound of §2.

**No shared pair.** For $M=\varnothing$ apply (1) of the README,
using $2d$ edges. For two blocks these are
$x_0y_1,x_0w_1,x_1y_0,x_1w_0$.

**One shared pair.** For $M=M_0$, the exact minimum drops to
$2d-3$. Here are the edges attaining it. Put $b_i=|S_i|-a_i$.
By (8) any $b_i>1$ uses $Q$ and hence loses the label in (6).
It suffices to show $\sum b_i\le d+1$.

* For two or three blocks use $x_iw_j$ for $i<j$. At most one
  $Q$ occurs. For $d\ge5$ use this rule on the first three and (1)
  on a cycle of the remaining $d-3$ blocks. Those remaining blocks
  have total score at most $d-3$.
* For four blocks use
  $x_0w_1,w_0y_1,x_1w_2,x_1w_3,x_3w_2$.
  If $x_1$ is selected, blocks 2 and 3 lack $w$, so contribute at
  most two together. Blocks 0 and 1 contribute at most three by
  $x_0w_1$. If $x_1$ is absent, blocks 2 and 3 contribute at most
  three by $x_3w_2$. Blocks 0 and 1 now contribute at most two.
  Indeed $b_1\le1$, and $b_0=2$ forces $Q$ at 0 and rules out
  both $y_1,w_1$. Then (2) gives $b_1\le0$.

All crosses join type $x$ to $w$ or $y$ except the single
$w_0y_1$ in the four-block case. That edge has no common site
neighbour in the displayed construction. No cross-neighbour list
contains adjacent sites from one block. Row disjointness follows
from (7).

**Sharp lower bound for every legal choice of crosses.** For each
$A\subseteq\{0,\ldots,d-1\}$ start from $F_B$. Remove both planted
$R$ contacts in $K_{Bi}$ for each $i\in A$ and the $N_B$ member of
$M$ if $A$ is nonempty and $M$ present. Take $Q$ in active blocks
$i\in A$ and $y$ alone in all other blocks. This avoids all selected
rows and gives, before crosses,
$$
                C+|A|-\epsilon[A\ne\varnothing],\qquad
                  \epsilon=[M\ne\varnothing].
$$
Each induced cross edge can cost at most one vertex, by removing
one endpoint per edge. At least $|A|-\epsilon[A\ne\varnothing]$
such edges are necessary. With independent fair choices of activity,
any fixed cross edge has probability at most $1/4$ of occurring,
since each endpoint belongs to at most one of the two local choices.
For $e$ cross edges,
$$
                  e/4\ \ge\ d/2-\epsilon(1-2^{-d}).
$$
Rounding gives $2d$ or $2d-3$ respectively for all $d\ge2$.
In particular even the old derangement (3) alone cannot pass.
It misses all these witnesses, including the full active set.
This also excludes a full 08 deficit certificate on these projected
rows, even if one counts only its five non-$Y,V$ sites in the
availability counters.

## 4. The exact shared resource formula

Now use $x$ of bit **zero** and $z$ of bit one. Fix any graph
$\Gamma$ on the blocks and orient each edge once. Assign block $i$
any nonempty $L_i\subseteq\{0,\ldots,d-1\}$, writing
$M(L_i)=\bigcup_{\ell\in L_i} M_\ell$. These label sets are separate
from the core contact sets $L_i^b$. Write $E^*=\{e_{hb}:h,b\}$.
For $j=\pi(i)$ use
$$
\begin{aligned}
 Y_i&=\{f,o_j\}\cup\{e_{hb}:h\ne i\},&
 V_i&=\{p_j\},\qquad T_i=T_i^*,\\
 U_i&=L_i^0\cup\{G_i^0,f\}\cup E^*\cup M(L_i),\\
 W_i&=L_i^1\cup\{G_i^1,f\}\cup M(L_i)
       \cup\{e_{h0}:h\}\cup\{e_{h1}:i\to h\text{ is absent}\}.
\end{aligned}                                                       \tag{9}
$$
Projection loses $o_j,p_j$ at $y_i,v_i$. Each new row is independent.
The markers $e,f$ have no contacts to the cores, to one another
or to free-label points. The remaining row checks are as in (7).
Here $Y_i$ avoids both its own anchors since the two markers of its
block are excluded. The old $p_j$ is absent from every other row.
The choices work on either the eight or the nine internal edges.

Add (3) of the README and $w_i z_h$ for every $i\to h$. The only
nontrivial disjointness in (3) after projection is $Y_i\cap T_j$
which is empty. For $w_i z_h$ the only possible shared marker
$e_{h1}$ has been omitted, the guard and the free $R$ neutrals
see bit zero, and the $B$ core contacts are confined to $i$.
In fact **among types $x,z,u,w,y$ across two blocks, exactly the
displayed $w_i z_h$ are individually legal**. Anchor pairs share
points of $Z_*$. The three types $u,w,y$ share $f$. Their
intersections with opposite-block anchors are forced by the
corresponding $e$ markers except for those omitted at $w$.

Use (6). It charges one for $x,z,u,w,t$ individually and two for
$xz,uw,xw,xt$. In the $B$ region $xw$ and $uw$ each miss the two
distinct bits. In the $R$ region $xw$ costs its reserved point and
a guard, and $uw$ costs two guards. The row at $t$ alone costs two.
Whenever $z_i,w_i$ are selected, $W_i$ forces the loss of all
labels in $L_i$. Consequently (4) holds with the union size.
For a single repair, a double $yv$ saves the unit of the untouched
successor and $Q$ costs at least one label. Thus every option works
locally too.

For any independent $A$ in $\Gamma$ take $F_B$, remove the two
planted $R$ contacts per active block and exactly the $N_B$ points
of $\bigcup_{i\in A}L_i$ among free labels. Select $Q$ on $A$ and
$y$ elsewhere. The marker and guard choices miss this trace, and
all selected cross pairs are forbidden by the preceding intersection
check. The resulting lower witness works against **any** legal cross
edges. Together with (5) it gives
$$
 \min_{\text{legal cross sets}}\alpha =
 C+\max_{A\text{ independent in }\Gamma}
       \left(|A|-\left|\bigcup_{i\in A}L_i\right|\right).            \tag{10}
$$

The same formula holds on any subset of repaired blocks, restricting
$\Gamma$ to it and fixing the original local contacts to all untouched
boundaries. For a repaired predecessor of an untouched block use
$y_io_j,v_ip_j$ in place of (3). The two distinct contacts go to
distinct old endpoints, with no common exterior neighbour on either
edge. Each old endpoint receives at most one such edge. The old links
use only their own charges, and a double forbids the old pair.
For the lower witness use $p_j$ at every untouched block. It misses
the $B$ trace, all chosen $y$ sites and all active $Q$ sites.

With singleton choices $\ell_i$ from prescribed menus, cap $C$ is
equivalent to distinct labels for every **nonadjacent** pair in
$\Gamma$. Necessity follows on the pair and sufficiency follows by
injectivity on each independent set. This realises list-colouring of
the complement (with the displayed palette). If $\Gamma$ is empty,
the maximum deficit occurs on the full set and optimising gives
$C+d-\nu$. With one common label the optimum for any $\Gamma$ is
$C+\alpha(\Gamma)-1$. For a complete $\Gamma$ the original matching
has size one yet the whole batch is paid. Without the additional
$w_i z_h$ edges, selecting $Q$ everywhere still gives $C+d-1$
against (3) alone. Hence no change of private partition can prove
cap $C$ by the 08 derangement bound for these same choices.

## 5. Keeping both Y and T empty

Keep bit zero at $x$. On the eight-edge graph take
$$
 Y_i=T_i=\varnothing,\qquad
 U_i=L_i^0\cup\{G_i^0\}\cup M_0,\quad
 W_i=L_i^1\cup\{G_i^1\}\cup M_0,\quad
 V_i=M_1\cup\{p_{\pi(i)}\}.
$$
The last contact drops on projection. The rows are independent,
$V_i$ misses the rows of $z,u,w$, and the free $R$ neutrals and
guards of $W_j$ miss $z_i$ for $i\ne j$. For $i<j$ add
$$
                   z_i w_j,\quad y_i v_j,\quad v_i t_j,\quad t_i y_j .
$$
These form a matching between each pair of blocks. The $z,w$
part is bipartite. On $y,v,t$ the increasing-index rule applies
the cycle $y\mapsto v\mapsto t\mapsto y$. A triangle on three
blocks would require the square of the cycle to agree somewhere
with the cycle, which never happens.

The private charge pays one for each single availability among
$x,z,u,w$ and two for $xz$ or $uw$, in the sense of lower bounds
on the same charge. By the independent pairs and triples in the
proof of (5), the only possible one-unit overruns of $1+a_i$ are
$Q$ (costs label 0) and choices containing $v$ with $y$ or $t$
(cost label 1). This proves local feasibility even ignoring the
lost contact. No two blocks can use the first overrun by $z_iw_j$.
The other three edges meet every product of the two choices
$\{v,y\},\{v,t\}$, so the second overrun also occurs at most once.
The labels are different. Equation (6) proves the cap.

For $d=2$, taking $Q$ twice in the §3 witness with label 0 forces
one edge between the two $Q$ sets. The trace $F_B$ minus just the
label-1 neutral permits each of the four products on $y,v,t$,
all giving $C+1$. The edge $v_0v_1$ is illegal through $M_1$.
Any other cross edge covers a row, a column or a single entry of
this two-by-two table. Two full rows or two full columns would
create a triangle through the internal edge $yt$. A row and a
column cover only three entries. Thus at least three edges on
these site types are required in addition to the edge on $Q$.
The four displayed edges attain equality.
