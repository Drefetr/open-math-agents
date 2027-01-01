# Recovering sites from sampled rows

One can start with arbitrary independent rows paying $a$ each.
They can overlap and their union can contain old edges. Sample
first, then put **only the repeats** into the joint graph of
[JointParts](JointParts.md). A common deletion handles all the
remaining incompatibilities. Its upper bound uses at most four
draw positions at a time, even when the number of sites is unbounded.

## 1. A common physical price

Use a four-clique-free graph $K$ of intrinsic safe cap at most $c$.
A safe set contains no triangle and no edge bare in the ambient
graph. With all witnesses in $K$ kept, put
$$
 f(I)=c-\max\{|T|: T\text{ safe in }K,\ T\cap I=\varnothing\}.
$$
Take any list $I_1,\ldots,I_p$ of independent rows with $f(I_i)\ge a$.
Use $p\ge2$, $k\ge1$, $t=k+p$ and
$\sqrt a/(16t)\ge1024\log(ta)$.
Write $U$ for their union and $R$ for the points occurring at
least twice. Put $r=\lfloor a/4\rfloor+1$.

Allow any preliminary deletion $B$. In $K-B$ keep up to $ka$
repeats as labels $X$, deleting the overflow $O=(R-B)-X$.
Partition $X$ into at most $k$ bins of size at most $a$.
Use the following records in $K-B-O$.

* A direct record is an old edge from $X$ to $U-B-O$.
* A tip record is a pair $x,y$ of labels in different bins
  together with one actual common neighbour $z$. Use every such tip.

Let $P$ be the maximum fractional packing of these records.
Each physical vertex has capacity one across **all** roles.
For each label pair the total weight of its tip records is also
at most $1/r$. Then
$$
               L(c)\ \ge\ |K|+pa-|B|-|O|-4P.                  \tag{1}
$$
All additions are bare. For a smaller cap $c<C$ in a least
failure use $h=M(c)-|K|$, with $M$ the triangle-free Ramsey order.
For $K=G-D$ at $c=C$ with $G$ maximum order and then minimum
marked, use $h=|D|$, reduced by one if $D$ touches a mark.
A bill $|B|+|O|+4P<pa-h$ contradicts either bound.

**Proof.** The dual has nonnegative prices $b_v$ on vertices
and $w_{xy}$ on label pairs, of total cost
$\sum b_v+\sum w_{xy}/r=P$. Direct records need endpoint sum
at least one. Tip records need their three vertex prices plus
the label-pair price to sum to at least one. Delete all vertices
priced at least $1/4$. Every direct record disappears. Each
remaining cross-bin pair sharing a tip has price above $1/4$.
While some label has at least $r$ such partners, delete it.
Each step consumes at least $r$ distinct priced pairs, never
reused. Thus the additional deletion costs at most $4P$.

Write $Y$ for the total deletion. In the surviving graph the
remaining labels are independent and anticomplete to every
private part $P_i=I_i-(R\cup Y)$. These parts are disjoint.
Install the joint graph from [JointParts §2](JointParts.md)
on the surviving labels and $p$ new groups of $a$ sites,
with group $i$ seeing $P_i$. The surviving cross-bin degrees
are below $r$, so the construction adds only bare edges.

For clarity, the price test is still in **the original $K$**.
An output safe set using group $i$ drops at most $a$ labels
and sites combined. The rest avoids $I_i$, including all lost
points of that row. It is safe in $K$ since deletions can only
make safety stricter on survivors and no added edge gives an
old edge a tip. Thus it has size at most $c-a$. This also
explains why deleting the endpoint of a direct record does
not spend row price again. A set without sites is safe in $K$.
This proves (1).

## 2. Averaging before solving the packing

Fix $B$ and use any joint distribution of lists, even sampling
without replacement. Write $q_x=\Pr(x\in R)$ and for distinct
$x,y$ write
$$
 d_{xy}=\Pr(x\in R,y\in U),\qquad e_{xy}=\Pr(x,y\in R).
$$
Use all old edges and common-tip triples of $K-B$ in one
fractional packing as above. For each vertex cap its weight by the probability it occurs in at
least one record, or any upper bound such as one. This probability
concerns the sampled record list before solving the packing.
Cap each direct edge by $\min(1,d_{xy}+d_{yx})$, and the
aggregate tip weight of each pair by $e_{xy}/r$. Denote its
optimum by $P_*$. The latter cap may use the smaller probability
of both points surviving as labels in different bins under any
specified binning rule. In particular at extremality
$$
 pa-h\ \le\ |B|+\mathbb E (|R-B|-ka)_+ +4P_*.                  \tag{2}
$$
Indeed keep as many labels as fit and average optimal packings,
extending missing records by zero. This gives a feasible packing
of value $\mathbb E P$. No interchange of a minimum with an
expectation is required. Equivalently, (2) failing guarantees a
single successful list with its own deletion and its own graph.

Here are bounds using only low moments. For independent identically
distributed draws put $v_x=\Pr(x\in I_1)$,
$v_{xy}=\Pr(x,y\in I_1)$. With $(p)_j$ the falling factorial,
$$
\begin{aligned}
 q_x&\le {p\choose2}v_x^2,\\
 d_{xy}&\le (p)_3 v_x^2 v_y/2 && (xy\in E(K)),\\
 e_{xy}&\le {p\choose2}v_{xy}^2+
 (p)_3 v_{xy}v_xv_y+(p)_4 v_x^2v_y^2/4 .
\end{aligned}                                                   \tag{3}
$$
Choose two witness positions for each repeat. A neighbour of a
repeat must use a third position by independence. Two pairs of
positions can share two, one or zero positions, giving the three
terms. The same counts with joint probabilities work for
exchangeable draws. For the overflow one can use
$\sum_{x\notin B}q_x$, or, writing $s=ka$, the bound
$2\sum_{\{x,y\}\subseteq V(K)-B} e_{xy}/s$ from
$(j-s)_+\le j(j-1)/s$. A deterministic bound on repeat count
can be much sharper.

Thus a large second moment of row incidence alone need not stop
the recovery. Once overflow is controlled the obstructions must
pack actual old edges or actual tips with the indicated simultaneous
incidences. For example a single tip pays at most one regardless
of its number of pairs. No estimate on the number of safe sets
is used.


For a direct enforcement test, take a join at $c=C-d$ on deleting
two pivots and sets of total further cost $j$. Use
$h=j+2+M(C-d)-L(C)$, as in [JointAvoidance](JointAvoidance.md).
Propose any distribution on lists of independent sets of enforcers
in that **finished join**. If the right side of (2) is below
$pa-h$, some row occurring with positive probability must miss
an intrinsically safe selection of size at least $C-d-a+1$.
Otherwise the same sampled construction beats smaller-cap order.
The distribution need not be supported on disjoint rows.

## 3. A test with large pairwise intersections

Take $p\ge3$, $L=4p^2$, $k=4{p\choose2}$, and $a$ sufficiently
large for the scale condition. On an independent domain $D$ put one
block of $4a$ vertices for each unordered pair of indices in $[L]$.
Let $I_i$ be the union of blocks incident with index $i$.
Realize the loss at exact trace $S\subseteq D$ as
$$
              d(S)=(2a-\min_i |S\cap I_i|)_+ .
$$
Use the subdivided realization of [SharedRamsey §4](SharedRamsey.md).
Indeed $|D|-|S|-d(S)$ is zero at $D$ and decreases weakly under
inclusion since one addition lowers loss by at most one.
There are initially no common tips on $D$.

Match the blocks in pairs with disjoint index sets. To do so,
split the indices into equal halves. Match within-half pairs
to corresponding pairs of the other half. On cross pairs apply
fixed-point-free involutions in both halves simultaneously.
For each matched block pair put a private common tip with a
pendant leaf on **each** of the $(4a)^2$ cross pairs of points.
This preserves every trace loss since one can always take all
leaves, and creates exactly the specified common-tip pairs.
The physical graph is triangle-free.

For $U\subseteq D$ we have $f(U)=d(D-U)$ by monotonicity.
Consequently $f(I_i)=2a$ and every positive row on $D$ contains
all but fewer than $2a$ points of some star $I_i$. Any two
positive rows intersect, even when their indices differ, by
the shared block of size $4a$. In particular with the old graph
unchanged and all new contacts bare, a triangle-free template
on new sites with rows on $D$ gains at most $2a$. Each site must
have positive row price, so no two sites can be adjacent.
The optimum empty trace then bounds their number.

Sample $p$ different indices uniformly. The repeats are exactly
the blocks on pairs of sampled indices, fitting $k$ bins by
splitting each block into four. There are no direct records.
A matched pair of blocks contributes only if four particular
indices occur, with probability $(p)_4/(L)_4$. Its total
packing weight when active is at most $4a$ by vertex capacity.
The averaged LP has the same bound scaled by the activation
probability, by summing the vertex capacities of one block.
Thus for $B=\varnothing$ the **expected** bill satisfies
$$
      4\mathbb E P \le 4P_* \le 16a\,\frac{\binom L2}{2}
                   \frac{(p)_4}{(L)_4}\le a/4.
$$
In fact a union bound gives positive probability of no active
block pair at all. Such a list recovers $pa$ sites at zero cost.
This separates sampling with joint wiring from keeping the
domain fixed. It illustrates why one should choose the shared
labels after selecting rows. It does not separate the method
from an optimal deterministic use of JointParts.

The control is below extremal order. At a genuine first failure
the missing step is to supply enough expensive independent rows
whose repeats fit and whose physical records cannot sustain (2),
or to exploit the avoiding selections when those rows are cheap.
The [checks](sampled_rows.py) test the moment counts, trace
optimization and block sampling. The packing and order arguments
are paper proofs.
