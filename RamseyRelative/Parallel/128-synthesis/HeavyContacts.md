# Clearing frequent contacts before sparse activation

A high user count at a single binary choice need not obstruct
[SparseActivations](SparseActivations.md). For a fixed selection
of the alternatives, either the union of **all** frequently used
contacts is safe or at most three physical points certify failure
on a positive fraction of requests. In the safe case the deletion
bill is at most $C$, independent of the frequency threshold. This
removes the apparent circularity in choosing the multiplier to pay
for the deletion.

The theorem below has no upper bound on the number of users of
any shared choice. It permits general private links. On the family
in §4 there is no contact shared by the entire packet, yet even
arbitrary sparse site graphs lose before a linear number of
shared blocks (linear in the opening cost) are touched. Afterwards
the same opening gives increased order at a smaller cap.

## 1. Scope correction and the order test

Let $H$ be the cleared four-clique-free graph of order $n-k$.
Let $I$ be an independent set of $l$ labels and $V=V(H)-I$.
Safety excludes triangles and bare edges in $H$, with all tips
frozen in this graph. Assume
$$
                   |S|+q|S\cap I|\le C-d                          \tag{1}
$$
for every safe $S$ in $H$, with $q\ge0$ integral and $d\ge1$.
Write $M(j)$ for maximum triangle-free order at independence at
most $j$ and $\Delta_j(C)=M(C)-M(C-j)$.

**First check the direct reduction.** If $N_H(I)$ induces a
bipartite graph, it has at most $2(C-d)$ vertices by its two
independent shores. Delete $I\cup N_H(I)$. Every intrinsically
safe selection left can take all of $I$ in $H$, giving drop
$D=d+(q+1)l$ from $C$ at loss at most $k+l+2(C-d)$.
Thus for $k=O(C)$ and $(q+1)l=\Omega(C)$, this pays strictly
for large $C$ since $\Delta_D(C)\ge M(D)=\Omega(C^2/\log C)$.
In particular the concrete globally bipartite case of
[SparseActivations §1](SparseActivations.md) at that scale is
already excluded regardless of the user counts. Its sparse
construction is valid, but its first-failure consequence there
is superseded by this observation. We use the more general
request theorem of that paper below.

## 2. A threshold that does not enter the bill

Choose fixed sets $P_i\subseteq V$ for $i\in I$. Also take
switches $j$ with user lists $U_j\subseteq I$ and two alternative
sets $B_j^0,B_j^1\subseteq V$. Require the two sets disjoint,
different switches on disjoint supports, and all switch supports
disjoint from all $P_i$. The $P_i$ may overlap each other.
There are at most $l^a$ distinct user lists, $a>0$ fixed.
Ignore empty lists. For names $T$ and bits $\sigma$ use the row
$$
 R(T,\sigma)=\bigcup_{i\in T}P_i\ \cup\
              \bigcup_{j:U_j\cap T\ne\varnothing}B_j^{\sigma_j}.
$$
A request passes if **every** setting gives a safe row in $H$
and every safe exterior set avoiding the row isolates and
containing no whole row edge can take $T$ in $H$. It suffices
to check that every bare neighbour of each requested label
is a row isolate, and every opposite edge in its link is a row
edge or meets a row isolate. This follows by testing the original
forbidden cliques, since two requested labels are never adjacent.

For instance a collection of bipartite pieces can use opposite
shores, with labels using a piece when they need its edges.
Other link components may be kept whole in $P_i$, including
nonbipartite ones. All interference between the parts must be
included in the row test. Taking $P_i=N_H(i)$ and no switches
is always a legitimate input to the test, though the rejection
probability may then be large.

Fix an integer multiplier $A\ge2$. Use the constants of
[SparseActivations §3](SparseActivations.md):
$$
 r=\lceil\log_2(128e^2 A)\rceil+2,\quad
 D_0=100A\log(8eA),\qquad
 \theta=\frac{D_0^{-6(a+1)}}{D_0 r}.
$$
For $v$ in a fixed set write $L_v=\{i:v\in P_i\}$. Form
$$
 Z=\{v:|L_v|\ge\theta l\}\ \cup\
                \bigcup_{j:|U_j|\ge\theta l}B_j^0.                \tag{2}
$$
Draw a request by $r$ independent uniform draws from $I$, ignoring
duplicates. Let $\beta$ be the rejection probability. For two
independent requests let $\gamma$ be the probability that they
intersect or their fixed parts intersect **outside $Z$**.

**Theorem.** For sufficiently large $l$, if
$$
             \beta<\min(1/32,\theta^3),\qquad
             \gamma\le 1/(16D_0),                                \tag{3}
$$
then $|Z|\le C-d$ and there is an output at cap at most $C-d$
with loss at most
$$
                  k+|Z|+l-(q+1)Al.                               \tag{4}
$$
One can use either alternative at each heavy switch in (2),
chosen once before sampling. In particular one can always take
the smaller one. If $Z$ is known directly to be cheap, the
$\theta^3$ condition can be dropped, retaining $\beta\le1/32$.

**Proof of the price.** Set all heavy bits to zero and extend
arbitrarily to the other bits. Each point of $Z$ belongs to the
row as soon as a draw meets its specified list of at least
$\theta l$ labels. Suppose $Z$ contains a bare edge or triangle.
Assign one of the first two or three draws to each of its points.
With probability at least $\theta^3$ all succeed and the same
forbidden clique occurs in the row for that fixed setting.
The request would fail, contradicting (3). This is simultaneous
even for overlapping lists. Thus $Z$ is safe in $H$, proving
the price by (1).

**Proof of the construction.** Lock the heavy bits to zero.
Delete $Z$ and restrict the passing rows to surviving points.
Test old safety and all original obligations in $H$. A surviving
isolate stays isolated, and a row edge lost by restriction cannot
be selected in full. Therefore a selection avoiding the new
isolates and taking no new row edge also answers the old row.
Two nonexceptional requests have disjoint restricted rows if
the bits of every light switch used by both are opposite.
The corresponding predicate has probability at most
$(r\theta)^2$. Identical lists use identical bits. The estimates
of SparseActivations §3 give a triangle-free site graph on at
least $Al$ sites. Adjacent requests are nonexceptional with
disjoint rows, and each independent site set requests at least
its own size in distinct names.

Remove $I$ and install $q+1$ disjoint copies of this site graph
on the same exterior. A row is triangle-free, no originally bare
edge acquires a tip, and adjacent rows are disjoint. In particular
every site edge and every contact to a row isolate is bare.
No four-clique occurs. The exterior part of a safe output set
can take every requested name together in $H$, since labels
are independent. At most $q+1$ times their number of sites were
selected, so (1) proves the cap. This argument allows an edge
that lost all its tips on deletion to regain a tip. It does
not require that it stay bare unless it was bare in $H$.

## 3. What a first failure must still supply

Suppose $(q+1)l=\Omega(C)$, $k=O(C)$, and $l\to\infty$.
Choose $A$ large enough that $k+C+l<(q+1)Al$ before setting
$\theta$. No term in that choice grows as $\theta$ decreases.
Consequently at a least failure every such representation has
one of the following obstructions for large $l$.

* A positive fraction of the $r$-draw requests fail the row test.
* At least $l^2/(64D_0 r^2)$ distinct unordered pairs of labels
  share a fixed contact used by **fewer** than $\theta l$ labels.

Indeed the probability of a repeated name across requests is
at most $r^2/l$. Each unordered pair contributes at most
$2r^2/l^2$ to the remaining exceptional probability. If both
obstructions are absent, (4) is negative, a strict reduction
even before using the exact Ramsey difference. The assertion
holds afresh after any common deletion of $O(C)$ vertices not
removing the labels, with the corresponding constants.

For the sufficient clique test in §2 the first alternative can
also be read from small lists. Assuming each singleton passes,
a failure at one setting has a failing pair or triple at the
same setting. A bare edge or triangle in the row needs at most
three names. For an original bare neighbour that loses isolation,
take its label and a name contributing an adjacent point.
For an opposite edge, if a singleton certifies it by an isolate
and the larger row fails, an adjacent point again needs only
one other name. Whole edges persist under enlargement. Thus
if $b_j$ counts failing $j$-subsets for some setting, then
$\beta\le r^2 b_2/l^2+r^3 b_3/l^3$. The test is sufficient and
the obstruction is relative to that test. It does not imply
failure of every possible decoder.

## 4. A mixed example where unrestricted user counts matter

Use [PacketBlocks §§3–4](PacketBlocks.md) with the following
parameters and extra contacts. This example tests (4) using
the measured size of $Z$. It will have $k=O(ql)$ with
$ql=o(C)$, so the coarse $C$ bound by itself is insufficient.

Write $L=\log N$, $u=\log L$. Take $C\in[N,2N]$ satisfying
$\Delta_j(C)\le B j N/L$ simultaneously, as in PacketBlocks §5.
Let
$$
 q=\lfloor L/u\rfloor,\quad b=\lceil4B(q+2)N/L\rceil,\quad
 t=\lfloor\eta u\rfloor,\quad
 g=\lfloor\lambda N/(tL)\rfloor,\quad l=gt .
$$
Here $\eta>0$ is a sufficiently small constant, then
$\lambda>0$ sufficiently small compared with $\eta$.
Use $t$ columns each serving $g$ labels, with one extra label
$x$ in the first column. Write $J=I\cup\{x\}$, $|I|=l$.
Each column has 17 copies of a triangle-free extremizer of
cap $r_0=\lceil K_0 b\rceil$ and the residue blocks off its
fixed maximum. Assign $b$ private blocks to each label of that
column as in PacketBlocks. This is possible because the greedy
allocation there only needs the assigned indices to occupy less
than half the extremizer outside the maximum. Indeed
$(g+1)b=O((\lambda/\eta)N^2/(u^2L))+O(b)$ and
$M(r_0)=\Theta(N^2/(u^2L))$. Use also the $q+1$ private edges
$zw$ per label of $J$, with $z$ joined to all other labels
and $w$ to the indexed one.

Split $I$ into three nearly equal classes. For each class add
$b$ private triangles with a designated edge. Both ends of
that edge see every label of $I$ **outside** the class, and no
other labels. Each triangle has a private third point. Add a
disjoint triangle-free extremizer of cap $c$. There is no
four-clique. Every extra triangle contributes two points
simultaneously with all label choices by omitting one designated
endpoint. Hence, as in PacketBlocks,
$$
 C=c+17r_0t+6b+(q+1)(l+1)+1,\qquad
 \delta(U)=q|U|+1\quad(U\subseteq J,\ |U|\ge2),
$$
where $\delta$ is the deficit of the largest safe set through
$U$. Every singleton in $J$ lies in a maximum. Choose $c$ by
the equation. It is positive by taking $\eta$ small.
The order ratio to $M(C)$ can be made arbitrarily close to one
from below: the simultaneous jump bound gives relative shortfall
$O(\eta)+o(1)$, and the nonpadding order is $o(M(C-c))$ since
$t\to\infty$ and $C-c\ge17r_0t$. No first failure is asserted.

Open $x$, all its bare neighbours, the remaining private $z$
points, and one designated endpoint in each private column block
assigned to $x$. This induced opening costs
$k=1+(q+1)(l+1)+q+1+b$. Equation (1) holds at $d=1$.
The whole label neighbourhood has more than $2C$ vertices
from the private blocks alone. The direct simultaneous return
by deleting it costs at least $bl$, exceeding the exact price
even at drop $1+l(q+1)$ by the jump bound.

**Before clearing the shared edges.** Even after fewer than $b$
additional exterior deletions, there remains an intact triangle
of each of the three types. Consider any site graph with requests
in $I$ satisfying the distinct-name count per independent set
in each group of tickets, with adjacent rows disjoint, and
requiring a site to hit each requested opposite edge still
supported in the exterior. For each group of $j$ tickets the
sites requesting a user of one fixed type induce a bipartite
graph by the two endpoints. There are at most $2j$ such sites.
Every site requests a name and is counted by at least two types,
so the group has at most $3j$ sites. With arbitrary credits
justified through $x$ the total tickets are at most
$(q+1)(l+1)$ by the deficit formula. Taking $\lambda$ small
makes $3(q+1)(l+1)<b/2$ and $\Delta_1(C)\le b/4$. Thus
even the loss before counting other deletions exceeds the jump.
This comparison uses induced exterior deletions and the stated
site tests, not arbitrary modifications of triangles.

**After clearing.** Give each designated extra edge a switch
between its endpoints, with its actual user list. Take the
other label contacts in full as fixed parts. For requests using
distinct columns every setting passes: different columns are
anticomplete, the private bare contacts are isolated and each
chosen extra endpoint is isolated in the row. The fixed parts
are disjoint across labels. For any fixed $A$, rejection has
probability at most $\binom r2/t=o(1)$ and $\gamma\le r^2/l$.
All three lists are heavy. The cost of (2) is $3b$.
Since $k+3b+l=O((q+1)l)$, choose $A$ a sufficiently large
constant, then take $N$ sufficiently large. Formula (4) now
lowers the cap and increases order on this same graph.

The remaining problem is to handle incompatible requests or
dispersed overlaps in fixed contacts. High participation in a
shared choice alone is no longer an obstruction in this regime.

[Checks](heavy_contacts.py) test the frequency implication,
the two-type counting per site and the mixed contact projection.
