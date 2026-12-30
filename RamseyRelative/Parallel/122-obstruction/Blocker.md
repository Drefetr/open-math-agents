# A mixed host that defeats paid spokes at all fifteen sites

**Theorem.** For every integer $t\ge40$ there is a simple $K_4$-free
mixed host of order $2t+121$ and safe cap $C=t+50$ with the following
property. For each of the four ordinary class choices, **every**
four-clique-free paid-spoke augmentation has safe size at least $C+1$.
This holds even without a bound on the number of marks. In particular
it holds under the strict total mark budget.

We use the [Paid](Paid.md) model. Keep the fifteen-site graph, all
prescribed contacts and the induced graph on D. Rows at adjacent sites
remain disjoint, equivalently the site edges stay bare. Add any contacts
at any sites. We allow marks on both new and prescribed spokes, and allow
previously bare exterior edges to acquire marks. The budget compares the
total numbers of marked edges after and before the replacement. Nothing
in the obstruction requires an individual payment rule.

At $t=40$ the order is 201 and $C=90$. The input has 1165 unordered
marks, the ordinary output has 594 and an example with two paid spokes
has 596. For every allowed output the **same nine candidate exterior
sets** suffice. After the rows are chosen one of these sets of size 87
works with either site list
$$
 I=\{0,6,7,14\},\qquad I'=\{0,6,12,14\}.
$$
Thus the conclusion concerns actual safe selections, independently of
any proposed return to the host.

## Why the obstruction works

The following sufficient condition is useful beyond this example. Suppose
D contains pairwise anticomplete complete tripartite blocks, disjoint
from $B\cup H$. Suppose every vertex of each block sees A and Q, and
**every edge in the block has a common neighbour in A and another in Q**.
Assume that $B\cup H$ together with any two whole parts from each block
is intrinsically safe on D and has size $C-3$. Here A and B can be the
minimal classes, since the proof uses only their compulsory contacts.

Both lists are independent. Every site of their union has a neighbour
in both the B and H groups, directly from the masks in
[bare.py](../../JointRepair/bare.py). Thus its row misses $B\cup H$.
Sites 6 and 7 see all A, and 12 and 14 see all Q. At any of these four
sites a row meeting two different parts of one block would give a
four-clique consisting of the site, the two points and their common
prescribed neighbour. Every contact it makes in a block is marked via
a prescribed neighbour.

Only site 0 remains. It can meet at most two parts per block, since three
would give a four-clique. In each block omit one of the parts it meets,
arbitrarily if it meets none. If it meets two, any retained contact is
marked via a contact in the omitted part. If it meets one, no contact
survives in the selection. This works even for partial contacts within
a part.

Call the resulting selection E. It is intrinsically safe, and all its
old marks survive because D is induced. Each relevant site sees an
independent subset of E with marked spokes. The lists themselves have
no edges. Hence E together with either list is safe. This proves the
criterion. The common-neighbour condition prevents the paid row from
using the pentagon argument of [Paid](Paid.md).

## Graph

All parts below are independent, and set contacts are complete joins.
There are no edges beyond those specified. Take the cycle
$x,u,y,v,w,l$ and its hub $a$. Give the remaining vertices these cycle
contacts.

| Labels | Size | Cycle neighbours |
|---|---:|---|
| $Y$ | 4 | $y,v,w$ |
| $L$ | 4 | $v,w,l$ |
| $p$ | 1 | $u,v,w$ |
| $H_0$ | 26 | $v,w$ |
| $q_0$ | 1 | $x,u$ |
| $Q^+=\{q_1,q_2,q_3\}$ | 3 | $x,u,y,l$ |
| $A_0,\{\alpha\}$ | $t-2,1$ | $u,y$ |
| $B_0,B_1,B_2,\{\beta\}$ | $t-21,10,10,1$ | $x,l$ |
| $s_u$ | 1 | $u$ |
| $U_1=\{s_x\},V_1$ | 1 each | $x$ at $U_1$, $w$ at $V_1$ |
| All remaining labels | below | empty |

Put $A=A_0\cup\{\alpha\}$, $B=B_0\cup B_1\cup B_2\cup\{\beta\}$,
$Q=Q^+\cup\{q_0\}$ and $H=H_0\cup\{p\}$. Choose three points
$D_A=\{c_0,c_1,c_2\}\subset A_0$. Introduce singletons $z,r,d$ and a
set S of size 12. Write $P=\{a\}\cup Y\cup L\cup\{z,r,d\}$, of size 12.

Take two complete tripartite blocks $(U_i,V_i,W_i)$ of part sizes 1 and
9 respectively, using the already listed $U_1,V_1$. The blocks have
no edges between them. Add these joins for each block.

| Part | A contacts | Q contacts |
|---|---|---|
| $U_i$ | $c_1,c_2$ | $q_0,q_1$ |
| $V_i$ | $c_0,c_2$ | $q_1,q_2$ |
| $W_i$ | $c_0,c_1$ | $q_0,q_2$ |

For each of the six parts T create an independent set $F_T$ of the same
size, seeing exactly $T\cup H_0$. Let $F_*$ be their union of size 30.
Complete the definition by the following joins.

| Left | Right |
|---|---|
| $a$ | $U_1\cup V_1$ |
| $Y\cup L\cup\{d\}$ | $B_1\cup B_2\cup U_2\cup V_2$ |
| $B_1$ | $U_2$ |
| $B_2$ | $V_2$ |
| $H_0$ | $A_0\cup Q$ |
| $B_0$ | $A\cup\{s_u\}$ |
| $A_0\setminus D_A$ | $B_1\cup B_2\cup\{\beta\}$ |
| $q_0$ | $\alpha,\beta$ |
| $s_u$ | $q_0,q_1$ |
| $z$ | $\{p,\alpha,\beta,s_u,s_x,q_0,q_1\}\cup B_1$ |
| $r$ | $\{p\}\cup B$ |
| S | $H_0\cup P$ |

## Local hypotheses and finite graph check

For clique exclusion we use a finite check in [blocker.py](blocker.py).
At $t=40$ it tests every edge for independence of the common neighbourhood
using [audit](../../JointRepair/witnesses.py). This is equivalent to
four-clique exclusion, since an adjacent pair of common neighbours would
complete a four-clique. Increasing t only adds independent twins in
$A_0\setminus D_A$ and $B_0$. A clique uses at most one vertex of each
twin class. The same reduction preserves edge support on the core and
on D because these classes are already nonempty in D.

The minimum rows are
$$
 X_i=\{x,u,a,y,l,p\}\cup Q,\quad
 X_j=\{y,v,a,u,w\}\cup Y,\quad
 X_k=\{w,l,a,v,x\}\cup L .
$$
The endpoints and their common tips are compulsory. After removing the
mate and common tips the two exclusive links have nonempty stars centred
at $(l,y),(u,w),(v,x)$ respectively, and otherwise only isolated vertices.
Each star costs one. The bare spoke $up$ costs one separately, and all
other spokes at the roots are marked. This proves the exact ambient prices
$10,9,9$ on these same rows. The union sizes are 20 and 15 for all three
and the two nines respectively. The exterior D removes the cycle, hub,
Y and L. We have $T=Q$, $J=\varnothing$, $R=D\setminus(Q\cup\{p\})$.
The R contacts at $u,x$ are $A\cup\{s_u\},B\cup\{s_x\}$, and A and B
are exactly the two crossing tip sets there. All four enlargements are
legal. The only edges in cycle-root links on D occur at $x,u$ and meet Q.
The exterior tips of cycle edges are Q on $xu$, $A\cup Q^+$ on $uy$,
H on $vw$ and $B\cup Q^+$ on $xl$. This gives the ordinary guard table.

The two paths $\alpha,q_0,s_u,q_1$ and $\beta,q_0,s_x,q_1$ have common
witness $z$ in D on all three edges. Both private tip types occur.
The link of p on D consists of isolated $z,r$. Each B point shares r
with p and a point of $A_0\setminus D_A$ with every $H_0$ point.
For $s_x$ use $z$ and $q_0$ respectively. Thus the common witnesses
required in [Bare §5](../../JointRepair/Bare.md) persist for either
choice of the second class.

## Cap proof

Count $A\cup\{s_u\}$ and B as the two arms. Their contribution is at
most t. Indeed the joins from $B_0$ to the first arm and from
$A_0\setminus D_A$ to B are bare. If both arms occur there are at most
$5+21=26$ points. All bare joins used here and below follow from
disjoint open neighbourhoods at their endpoints in the displayed graph.

**When $H_0$ is missed**, each part T and $F_T$ contribute at most
$|T|$ together by their bare join. This gives 30. S and P contribute
at most 12 by their bare join. Allow four for Q and four for the cycle
and p together. If $Q^+$ is hit, $uy,xl$ are forbidden pairs. Without
p that allows four roots. With p, u is excluded and $vw,xl$ are forbidden,
allowing three. When $Q^+$ is missed, the three unused points pay even
for six roots and p. The sum is at most $t+30+12+4+4=t+50$.

**When $H_0$ is hit**, the bare joins exclude $F_*,S,Q,A_0$.
Allow 26 for $H_0$, 20 for the two blocks, t for the arms, and four
for p, the cycle and the hub. Each block hits at most two parts by
triangle avoidance.

* If $B_0$ is absent the arms contribute at most $2+21=23$, saving
  at least 17. This pays for all eleven other P points and even the
  full excess on p, cycle and hub.
* If $B_0$ is present, r is excluded by bareness. The pairs $vw,xl$
  cannot be taken in full. Without p there are at most four roots and
  hub combined, since a selected hub allows only independent cycle roots.
  With p, u is excluded. Four roots and hub combined then require the
  hub and $x,y,w$. They forbid both $U_1,V_1$ by the triangles at the
  hub through $x,w$. The first block loses one, paying for this excess.
* Still with $B_0$ present, it remains to pay for $Y,L,d,z$. Missing
  either $B_1$ or $B_2$ saves ten arm points, since the first arm is
  absent. If both are hit, z is excluded by its bare join to $B_1$.
  Taking even one of $Y,L,d$ forbids both $U_2,V_2$ by triangles with
  the selected $B_1,B_2$ points. The second block then loses nine,
  paying for all nine possible points. This charge is separate from
  the first block.

This gives $S(G)\le t+50$ in all cases.

## Tight selections and payment

Take B, H and any two whole parts per block. The size is $t+27+20=C-3$.
The only edges beyond the two selected complete bipartite graphs are
the joins from $B_1,B_2$ to $U_2,V_2$ respectively. These have witness
d in D, and each selected block edge has a witness in the omitted part.
There is no selected triangle. These nine selections accept $y,l,v$,
proving equality. Those three roots always return to an intrinsically
safe exterior, so each selection is maximum. Any independent auxiliary
guard outside the ordinary classes can also be avoided by omitting the
part it touches in each block.

The block table gives precisely the shared A and Q neighbours in the
opening criterion. Thus every paid output has size at least $C+1$.
The budgeted class is nonempty. The ordinary rows give only the marks
of D. Joining site 0 to one point each of $U_2,V_2$ adds exactly two
marked spokes. Its row is triangle-free and disjoint from all adjacent
rows, the edge of the two points is already supported, and $yv$ is
still lost. Both examples spend strictly less than the input count.

For the opposite orders of Bare §3 use
$$
 S\cup F_*\cup Q\cup\{p\}\cup B,\qquad
 S\cup F_*\cup Q\cup\{p\}\cup A\cup\{s_u\}.
$$
Both have size $C-3$. The only selected edges are among the contacts
of $q_0,q_1$ with $\alpha,\beta,s_u$ and are supported by $z$.
They give the two required opposite traces, each admitting four sites
in its own order.

## Deterministic replay

Use Python 3.10+ with assertions from this directory. The script imports
the pinned JointRepair helpers via [test_guard.py](test_guard.py).
It constructs the entire graph, performs the clique and price checks,
tests both paths and closures, and checks ordinary coverage, legality,
actual selections and mark counts. For an independent cap audit it uses
[guard.cap](../../JointRepair/guard.py), which compresses independent
twins and branches on deleting or keeping a class in the hypergraph of
bare pairs and triangles. A retained class forces out its partners in
bare pairs and shortens incident forbidden triples. The two branches
exhaust the choices since any selected twin can be extended to its
entire class. It also computes the ordinary output cap in all four cases.

The universal check verifies every cross-part pair and both mandatory
neighbours, then runs through $7^2=49$ possible patterns of parts met
by site 0. In each block the choices are empty, one of three singletons,
or one of three pairs. It checks independence using the whole retained
parts and support from every possible contact in the omitted part of a
touched pair. This is a sufficient check even for rows splitting twin
classes. The other four rows are handled by the pointwise common-neighbour
argument, without symmetry assumptions about the edited graph.

~~~text
python -B blocker.py
order 201 input 90 prices 10 9 9, paths 3 3, marks 1165 594
maximum exterior 87 traces 9 row-0 patterns 49
two-spoke example marks 596
4 enlargements, 2 opposite traces, ordinary cap 91 paid output lower bound 91
~~~

The proof uses the finite clique check above and no new compiled Lean.
These are local examples, with no assertion of first-failure minimality.
What remains open is whether additional first-failure restrictions exclude
this obstruction or a different comparison works. In particular allowing
shared contacts on adjacent rows would also mark site edges and falls
outside the paid-spoke model used here.
