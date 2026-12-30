# Every legal augmentation raises the cap

**Theorem (paper proof).** There is a family of finite simple $K_4$-free
hosts in the five-tip mixed setting, with exact pair prices $10,9,9$,
$J=\varnothing$ and both alternating support paths, for which **every**
legal [Guard §1](../../JointRepair/Guard.md) augmentation has safe size
exactly $C+1$ when the host has safe size $C$. This holds for all four
[Bare §2](../../JointRepair/Bare.md) enlargement choices. More strongly,
after seeing the rows one can choose **one** intrinsically safe exterior
set of size $C-3$ compatible with either of the two lists
$$
 I=\{0,6,7,14\},\qquad I'=\{0,6,12,14\}.
$$
The same set works for both. On the example in [rise.py](rise.py) the order
is 233, the cap rises from 143 to 144 and the unordered mark count drops
from 4173 to 2923.

Legal means that the graph on the fifteen sites, all ordinary contacts and
the induced graph on D are kept. Each final exterior row is independent,
and rows at adjacent sites are disjoint. Extra contacts are arbitrary
subject to these conditions. The result concerns the actual maximum safe
size in each edited graph, including choices without a quartet certificate.

## How the obstruction works

The part of the exterior needed for a maximum selection consists of
$B,H$ and ten complete tripartite columns. Take two whole parts per
column. Every column vertex sees both A and Q, so sites 6 and 7 bearing
A and sites 12 and 14 bearing Q cannot touch any column. All five sites
of $I\cup I'$ must miss B and H by disjointness. This leaves only site 0
to contend with. Its independent row touches at most one part per column.
Omitting that part pays for **all** its contacts simultaneously.

For the cap upper bound, each group of five columns has two pentagons
running through it. A vertex seeing both pentagons forces a loss since
an independent set hits at most two parts on each pentagon. This pays for
the hub, the eight private tips and four additional vertices. The pentagon
edges are supported inside D even after the hub and private tips disappear.

## Construction

Take integers $t\ge5$, $m_1,m_2\ge1$, $m=m_1+m_2\ge13$. Here m denotes
only the sum of the two weights. The order and cap are
$$
 n=28+2t+15m,\qquad C=t+8+10m.
$$
All named sets are disjoint unless defined as unions. Use independent
parts and complete joins throughout. The following rules give all edges.

Start with the cycle $x,u,y,v,w,l$ and universal cycle hub $a$.
The other labels and their contacts on the cycle are as follows.

| Set | Size | Cycle neighbours |
|---|---:|---|
| $Y$ | 4 | $y,v,w$ |
| $L$ | 4 | $v,w,l$ |
| $p$ | 1 | $u,v,w$ |
| $H_0$ | 4 | $v,w$ |
| $Q=\{q_0,q_1,q_2,q_3\}$ | 4 | all see $x,u$, the last three also see $y,l$ |
| $A=A_0\cup\{\alpha\}$ | $t-1$ | $u,y$ |
| $B=B_0\cup\{\beta\}$ | $t$ | $x,l$ |
| $s_u,s_x$ | 1 each | $u$ and $x$ respectively |
| $z,r,d$ | 1 each | none |

Put $Q^+=Q\setminus\{q_0\}$. Add these joins in the core.

| Left | Right |
|---|---|
| $A_0$ | $B\cup H_0$ |
| $B_0$ | $\{\alpha,s_u\}$ |
| $H_0$ | $Q$ |
| $q_0$ | $\{\alpha,\beta\}$ |
| $\{s_u,s_x\}$ | $\{q_0,q_1\}$ |
| $z$ | $\{p,\alpha,\beta,s_u,s_x,q_0,q_1\}$ |
| $r$ | $\{p\}\cup B_0$ |
| $d$ | $A_0\cup Q^+$ |

Define $P=\{a,r,d\}\cup Y\cup L$. Choose distinct $b_0,b_1,b_2$ in
$A_0$ (these three labels are on the A arm). In each of two blocks, use
five columns indexed modulo five. Block $i$ has parts $U_j,V_j,W_j$ of
size $m_i$ in column $j$. Join all three pairs of parts within each
column. Join consecutive U parts cyclically, and do the same for V.
Call the ten U and V parts the ends. There are no interblock edges.

* Join all ends to P. Also join the first block's ends to $z$ and the
  second block's ends to $s_x$.
* Give U and W the colour sequence $(0,1,0,1,2)$ in column order. Give V
  the same sequence plus one modulo three. Join each part of colour $c$
  to $b_c$ and $q_{c+1}$.

### Local checks

The core is $K_4$-free. For a direct check at a cycle
edge its common neighbours are independent. In the nonroot neighbourhood
of a single cycle vertex the only possible edges are from $q_0,q_1$
to arm labels or $s_u,s_x$, hence no triangle. Away from the cycle and
blocks, $a,Y,L$ are isolated. The neighbourhoods there of $z,r,d,H_0$
are triangle-free by the core table, and removing these leaves a triangle-free
graph. Indeed, after deleting $q_0\beta$ the nonisolated vertices split
into independent sets $A_0\cup\{\alpha,s_u,s_x\}$ and
$B_0\cup\{\beta,q_0,q_1\}$. The deleted edge has no common neighbour
in this remaining graph.

In a block the only triangles use all three parts in a column. No core
point sees all three. The common core neighbours of a block edge are
independent. For an end-to-end edge they lie in P plus the single
block-specific extra point, and for an edge to W they lie in the two
colour contacts. The core neighbours of a single block point split into
these two independent sets. This proves clique exclusion.

The three price rows are
$$
 X_i=\{x,u,a,y,l,p\}\cup Q,\quad
 X_j=\{y,v,a,u,w\}\cup Y,\quad X_k=\{w,l,a,v,x\}\cup L .
$$
Indeed both endpoints and all common tips are compulsory. In the two
exclusive links of each pair the residual edges are nonempty stars centred
respectively at $(l,y),(u,w),(v,x)$ in the displayed endpoint orders.
Each costs one more point. The only bare cycle-to-exterior spoke is $up$,
a separate compulsory point. This also verifies sufficiency of the rows.
Their union has size 20 and the last two have union size 15. Thus D removes
just the roots, hub, Y and L. We have $H=H_0\cup\{p\}$, $T=Q$ and
$R=D\setminus(Q\cup\{p\})$. The R contacts of $u,x$ are $A\cup\{s_u\}$
and $B\cup\{s_x\}$ respectively, with actual crossing tips A and B.
The only enlargement choices add either or both extra points.

The ordinary coverage table holds directly. All root spokes except $up$
are marked, the only root links with edges on D are at $u,x$ and all
such edges meet Q. The exterior tips of root edges are Q on $xu$,
$A\cup Q^+$ on $uy$, H on $vw$ and $B\cup Q^+$ on $xl$.
The paths $\alpha,q_0,s_u,q_1$ and $\beta,q_0,s_x,q_1$ have all three
edges supported by $z$ in D. The link of p on D consists of isolated
$z,r$. Every B point shares a neighbour with p via $r$ or $z$ and with
each $H_0$ point via $A_0$. For $s_x$ the corresponding witnesses are
$z$ and $q_0$.

## Exact cap in the original graph

First remove from the count all block points and the thirteen points of
$P\cup\{z,s_x\}$. We claim at most $t+8$ of the remaining core can
be selected, using the full ambient marks.

The two arms $A\cup\{s_u\}$ and B together contribute at most $t$.
The joins of $A_0$ to B and $B_0$ to $\{\alpha,s_u\}$ are bare, so
hitting both arms leaves only $\alpha,s_u,\beta$. The bare join between
$H_0$ and Q allows at most four points there. Budget four more for the
roots and p.

* If $Q^+$ is hit, neither $uy$ nor $xl$ can be taken in full. With p
  absent this allows four roots. With p present, u is excluded and
  neither $vw$ nor $xl$ can be taken in full, allowing three.
* With $H_0$ and B hit, the restrictions on $vw,xl$ give the same bound.
  With $H_0$ hit and B absent, the bare join to $A_0$ leaves at most two
  arm points. The saving of at least three suffices even for all six
  roots and p.
* Otherwise at most $q_0$ occurs from $Q\cup H_0$. The saving of at
  least three again suffices.

A block contributes at most $10m_i$ since a triangle prohibits hitting
all three parts of a column. If any point seeing all its ends is selected,
the selected ends must be independent. At most four end parts and five W
parts can then occur, costing at least $m_i$. Any selected member of P
therefore costs at least $m\ge13$ across the blocks, enough for all
thirteen points set aside. If P is missed, $z,s_x$ each cost at least one
in separate blocks. This proves $S(G)\le C$.

Choose any two parts in every column, taking all their vertices, and call
the result K here. The set
$$
 E=\{p\}\cup H_0\cup B\cup K
$$
has size $C-3$ and is intrinsically safe on D. Its fixed core is
independent and has no contact with the blocks. The only possible block
triangles would require all three parts. Column edges have a witness in
the omitted part and cyclic edges have witness $d$ in D. Returning
$y,l,v$ proves equality and shows these selections attain the exterior
maximum, since those three roots always return.

For the two [Bare §3](../../JointRepair/Bare.md) orders take K to consist
of all ends and use the bases $\{p\}\cup Q\cup B$ and
$\{p\}\cup Q\cup A\cup\{s_u\}$ instead. These again attain $C-3$.
New core edges in the selection have witness $z$, and selected
core-to-end contacts have witness $d$. Adjacent ends have different
colours and the two core contacts of a colour are independent. Hence no
new selected triangle occurs. These give the opposite traces.

## Universal quantifier over final rows

In each of I and $I'$ the sites are independent. Each site in their union
has a neighbour in each of the B and H groups, by the fixed masks in
[bare.py](../../JointRepair/bare.py). Thus no row of these sites can
contain a point of B or H. Sites 6 and 7 see all A, and 12 and 14 see
all Q. Independence excludes every block point from each of these four
rows, since every block point sees a member of both A and Q.

For each column omit the part touched by row 0, or any part if untouched.
Two touched parts are impossible by the complete join. The resulting E
above therefore misses every row of $I\cup I'$. The new site edges and
spokes are bare by legality and triangle freedom of the site graph.
The exterior marks are exactly those computed on D. Thus E with either
list is safe and has size $C+1$. This argument uses only the compulsory
contacts, so all enlargements are covered.

For the reverse inequality a safe output selection projects to an
intrinsically safe exterior and an independent site list. At least the
list length minus one roots can return by the ordinary guards, since
every used group excludes its class. This follows from Guard §1 or the
366 independent lists checked below. Hence the output cap is exactly
$C+1$. All output marks lie in D and $yv$ is lost.

## Deterministic verification

From this directory use Python 3.10+ with assertions. The script imports
the same pinned JointRepair helpers as [test_guard.py](test_guard.py).
No solver or new Lean compilation is used.

~~~text
python -B rise.py
order 233 prices 10 9 9, paths 3 3, marks 4173 2923
ordinary maximum 13 block maxima 10/9 times (7, 6) host cap 143 trace sizes [140, 140, 140]
local omissions 243 x 243, enlargements 4, site lists 366 universal output cap 144
~~~

The independent cap audit branches on inclusion and exclusion of each
ordinary core vertex with ambient marks, pruning by remaining cardinality.
It enumerates all subsets of fifteen part representatives per block, both
without and with independence of the selected ends. Identical rows within
each part justify multiplication by its size. All subsets of the thirteen
set-aside points are checked against the two losses. For the universal
lower bound it checks the two fixed lists, the forced contacts and complete
joins, and all $3^5$ local omissions per block. The two omission checks
compose since the blocks are anticomplete and share the same fixed
selection. The proof above handles arbitrary partial contacts in a part.

The example is local. It makes no first-failure or Ramsey-order claim.
The next question is whether minimum-marked first failures can realize this
obstruction, or whether changing the site graph or allowing paid marked
spokes gives a comparison even here.
