# One maximum for a whole set of path requests

[TracePaths §3](TracePaths.md) permits different maxima for
different targets. Here one maximum through a label must supply
distinct representatives for the entire target set. The obstruction
to this conclusion has an odd-cycle deletion price on **actual
private maxima**. The result uses maximum order directly, with
no packet or link-colouring hypothesis.

Section 4 gives an infinite family where every proper subset of
the requests can be served simultaneously, with private maxima
and disjoint paths, yet the full request gives an order gain of
one vertex per label. The number of targets is arbitrary.

## 1. An exact order formula

Let $G$ be four-clique-free of safe rank at most $c$. Safety
excludes triangles and bare edges. Write $L(c)$ for maximum
order at this cap, $k=L(c)-|G|$. Take independent labels $P$
with disjoint open neighbourhoods. Delete $Y$ off $P$, and put
$H=G-Y$ with witnesses recomputed. A private maximum at $i$
means an intrinsically safe $c$-set of $H$ meeting $P$ just at
$i$. Use a list system $B=(B_i)_{i\in P}$ with
$$
 B_i\subseteq V(H)-N_H[P],\qquad
 \operatorname{dist}_H(i,x)\ge3\quad(x\in B_i).
$$
Allow infinite distance. Require the union of the graphs
$H[B_i]$ to be bipartite. This is a common colouring of
the physical points, with constraints only between points
used at the same label. Let $b(Y,B)$ count
the labels $i$ for which $B_i$ hits every private maximum,
including when there are none. Then
$$
         L(c)-|G|\ \ge\ \max_{Y,B}\big(b(Y,B)-|Y|\big).           \tag{1}
$$
The right side is the **exact** best gain for the following
operation, allowing arbitrary active subsets. In particular one
can use all successful labels simultaneously. At the least failing
cap use $|G|=L(C)$, with no assumption on its excess. Below it
$L(c)=M(c)$ is the triangle-free order at independence cap $c$.

**Construction.** Fix a red-blue colouring of that union.
For each active label $i$ add a copy seeing $N_H(i)$ and all
other labels. Join the original $i$ to all red points of $B_i$
and its copy to all blue points of $B_i$. No copies are adjacent.
This combines the cross edges of [CrossSites](CrossSites.md)
with [BipartiteVeto](BipartiteVeto.md), allowing the two lists
to vary at every label in one common colouring.

All added contacts to the lists and all cross edges are bare. Indeed
lists on one side are independent and avoid the corresponding
link and all labels. Red and blue are disjoint even across
different labels, so a cross edge has no tip in the lists. Disjoint
links exclude its remaining possible tips. The only new
triangles are a copy with a link edge already supported in
$H$ by its original. Thus the graph is four-clique-free and
no bare edge of $H$ gains a tip.

Project selected copies to their originals. The result is
safe in $H$ since each copy tests the full surviving link
and the labels are independent. An excess must use an
original and its copy together. This excludes every other
label and copy, so the old part is a private maximum missing
$B_i$. Conversely any such maximum lifts by adding the copy:
its selected link neighbours have tips in the surviving link,
no link edge is selected, and both lists are missed. Hence
the cap holds exactly when every active label is counted by
$b(Y,B)$. This proves (1). The lists at inactive labels may be empty.

## 2. The obstruction on private maxima

Prescribe any independent target set $D$ at distance at least
three from every label. Define in $G$
$$
 R_i=D\cup\{x\in N_G(D):\operatorname{dist}_G(i,x)\ge3\}.
$$
All $R_i$ miss $N_G[P]$. Seek a private maximum $T_i$ in
$G$ avoiding $R_i$. This excludes the targets themselves and
forces **every selected neighbour of every target** to be
within two steps of $i$. In particular it works for marked
targets without any restriction on their links.

For each label $i$ failing this test, and for **every**
private maximum $T$ at $i$, choose one point in $R_i\cap T$.
For any subset $A$ of failing labels let $V_i$ be the points chosen at $i$ and
$F_A=\bigcup_{i\in A}G[V_i]$. Then for every such choice
$$
                  \operatorname{oct}(F_A)\ge |A|-k,           \tag{2}
$$
where $\operatorname{oct}$ is the minimum number of vertices
whose removal makes the graph bipartite.

Indeed delete such a transversal $Y$ and use $B_i=V_i-Y$ for $i\in A$
and empty lists elsewhere.
Every private maximum in $H$ was safe in $G$. Its chosen
point survives and distances cannot decrease. Apply (1).
This proof charges a point once however many maxima used it.
It even works if one only calls a label failing when it has
no private maximum with a near matching as in §3, since this
implies failure of the avoidance test.

Thus at least $|P|-k-\operatorname{oct}(\bigcup_i G[R_i])$
labels pass. More precisely the price applies to **every**
subfamily of failures and even after shrinking each private
trace to a single witness. If at full order one label fails,
every such choice at that label contains an odd cycle. For
$D$ a singleton, $R_i$ can contain a triangle. The one-target
marked-link operation in TracePaths still applies there since
it only needs one near point per blocker. The stronger test
here requires all selected neighbours near.

## 3. The two matchings

Fix $Y$ off the labels and the targets. One can recompute the
$R_i$ in $H$ and take lists $B_i\supseteq R_i$ as in §1 whenever
$\bigcup_i H[R_i]$ is bipartite. Write $s=k+|Y|$. At all but $s$ labels
there is a private maximum in $H$ missing $B_i$. Inside each
such maximum $T_i$, project every blocker of every $d\in D$
to any one member. A blocker is a bare neighbour or an entire
selected pair in the link, with witnesses in $H$. For any
subset of targets, drop the union of the projected points
and insert that subset. Independence of $D$ ensures safety.
The cap therefore gives Hall and an injection
$$
                          D\longrightarrow T_i
$$
along those projections. Each image $x$ for $d$ supplies a
path $i,y,x,d$ in $H$. The last interior points are distinct
for all targets in that one maximum. The first steps within
a label may repeat.

In addition designate one target per label, allowing repeats.
At least $|P|-s$ labels can be served with **distinct images
of the designated targets across labels**. To prove this,
fix one inner matching for every eligible private maximum.
For any $A\subseteq P$ take the union $X$ of the designated
images over all such maxima at its labels. These points are
off $P$. Delete $X$ as well, retaining $B_i-X$ at each label. A new private
maximum avoiding its new list at a label in $A$ would have
been eligible before, since intrinsic safety implies earlier
safety and distances only increase. Yet it lost its own
chosen image. Formula (1) gives $|X|\ge |A|-s$, proving
the claim by Hall with dummy points. The designated paths
have disjoint interiors by the disjoint label links and
the distance of $D$ from $P$.

For completely disjoint sets of last interior points, greedily
take a maximal family of inner matchings on distinct labels,
with disjoint images. If there are $m$ such matchings, their
$m|D|$ images meet every eligible maximum of every unused
label. The same deletion gives
$$
                     m\ge (|P|-s)/(|D|+1).
$$
None of these assertions requires the maxima for different
labels to be equal.

## 4. Every proper request can pass

Fix $q\ge4$ targets and $l\ge1$ labels. Use a cyclic sequence
of $q$ bits, requiring equality on consecutive positions
except on the closing edge, which requires inequality.
The full system is inconsistent and every proper induced
subsystem is soluble. We encode this on one triangle-free
host, with a genuine maximum for each partial request.

At each position $j$ take $2l$ independent options $X_j$,
one per bit and label index. Across consecutive positions
join every pair of options violating their constraint.
These edges alone form a triangle-free graph since $q\ge4$.
At each position use the [binary switches](ContactTables.md)
on its options. Put the options at leaves of a full binary
tree, with a disjoint edge per internal node. The ends see
respectively all leaves in the two child subtrees. Use
no tree edges. If there are $b=2l-1$ switches, the options
and switches contribute at most $b$ with no option, and
at most $b+1$ with any positive number $a$ of options.
Indeed exactly $a-1$ branching nodes lose both ends. Both
bounds are attained for any fixed allowed selection of
options by taking an available end at each other node.

At position $j$ make a pentagon
$$
                        d_j,\ X_j,\ a_j,\ b_j,\ v_j
$$
in cyclic order, using the whole option set in place of
one vertex and all contacts to its two neighbours.
Add just one further edge $v_1v_2$. For each label $i$
and position $j$ add $y_{ij}$ seeing $i$ and all of $X_j$.
Give every $y_{ij}$ and every label its own pendant leaf.
There are no other edges. The new neighbourhoods produce
no triangle: options at a position are independent,
switch ends see disjoint sets of options, and the added
edge has ends at different positions with no common neighbour.

The cap is
$$
                       c=q(b+2)+l(q+1).
$$
The switch bound reduces each position to the independence
bound two on a pentagon. Each pendant edge contributes at
most one. To attain the bound choose one label $i$ and take
it with the leaves on all other labels and on all $y_{ij}$.
For any proper target request, omit just one position outside
the request and solve the remaining bit constraints. At each
solved position select one option of that bit and $b_j$.
At the omitted position take $a_j,v_j$. Fill the switches
optimally. This is a private maximum avoiding all targets.
Every requested target has only a selected option as its
blocker, supplying the path through $y_{ij}$. Even across
all $l$ labels use the corresponding option indices, giving
distinct paths and images for the entire proper request.

In contrast no independent selection can contain an option
at every position. Choosing one from each would solve the bit
system. Only the options can serve as near neighbours of
$d_j$ since $v_j$ has distance at least three from every
label. Thus no maximum supplies near paths to the full set.
Here every $R_i$ equals $D\cup\{v_1,\ldots,v_q\}$ with
$D=\{d_1,\ldots,d_q\}$. This induces a matching plus one
edge joining two of its ends, hence is bipartite. Formula
(1) with no deletions gains $l$ vertices. The corresponding
two shores must split $v_1,v_2$, which cannot both be put
on a single independent list.

This separation is below maximum order. It shows why checking
all smaller target sets does not suffice for the simultaneous
witness requirement. At maximum order the unresolved case
is whether the odd-cycle price on actual private traces can
persist whenever no suitable joint maximum exists.

[Checks](joint_trace_paths.py) test (1) against physical
graphs and verify the cycle construction. These are symbolic
proofs with local checks.
