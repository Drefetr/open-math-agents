# Exterior contacts can block several responses in one opening

In [OrderedOpenings §5](OrderedOpenings.md) a single maximal safe
set defeats all the proposed openings. Here changing the contacts
gives a **gain of $k$ vertices** on that entire family. More generally,
one opening can exclude a neighbourhood of each of a list of earlier
responses. The construction needs low degree only towards the
**earlier** sets in the list. This yields a stopping alternative in
one maximum-order graph in §4.

## 1. A finite order test

In a four-clique-free graph of safe rank $C$, safe means avoiding
all original triangles and edges in no triangle. Write $d(S)=C-|S|$.
Take disjoint independent rows $A,B$ and delete a set $P$ disjoint
from both, with $|P|<2k$. Install $K_{k,k}$ on new sites. For each
site $s$ on side $I=A,B$ choose an independent set $Y_s$ outside
$A\cup B\cup P$. Require disjoint unions of labels on opposite sides
(that is, no label occurs on both sides). Give $s$ precisely these
old neighbours
$$
                 Y_s\ \cup\ (I-N_G(Y_s)).
$$
Each row is independent and opposite rows are disjoint. Thus every
new edge is bare, no old bare edge gains a tip, and the output is
four-clique-free. Surviving old edges may lose tips.

For nonempty $J$ on a single side $I$, write $j=|J|$ and
$$
 Y(J)=\bigcup_{s\in J}Y_s,\quad
 L(J)=I\cap\bigcap_{s\in J}N_G(Y_s),\quad
 D(J)=P\cup(I-L(J))\cup Y(J).
$$
The row loss is an intersection. For example a uniform bound $b$
on $|I\cap N_G(Y_s)|$ costs at most $b$ even for the entire side.

An order gain follows if every inclusion-maximal originally safe $S$
and every such $J$ satisfy
$$
                 d(S)+|S\cap D(J)|\ge j.                         \tag{1}
$$
Indeed any excess has old part $R$ originally safe, disjoint from
$D(J)$, of size at least $C-j+1$. Every maximal original extension
$S$ of this one $R$ violates (1), since $|S-R|\le j-1-d(S)$.
This sufficient test allows the old part more freedom than it may
have after support loss.

For a list of originally safe targets $H_i$, suppose on both sides
$$
             |H_i\cap Y(J)|\ge j+r                                \tag{2}
$$
for all $i,J$, with $r\ge1$. For every such extension,
$$
 |H_i-S|\ge 1+r+d(S),\qquad |S-H_i|\ge 1+r+d(H_i).                 \tag{3}
$$
Indeed $|H_i-R|\ge j+r$, then subtract $|S-R|$ and use the size
difference. Thus it suffices to cover the possible extensions by
the regions $|H_i-S|\le r+d(S)$. One may also credit hits in
$P\cup(I-L(J))$ in (2) by using $D(J)$ instead of $Y(J)$.

## 2. Constructing the contacts

Let $M(a)$ be the largest triangle-free order of independence number
at most $a$. Take $q$ ordered safe targets, a nonnegative integer
$D$, and put
$$
 X_i=A\cup B\cup H_1\cup\cdots\cup H_{i-1},\quad
 Z_i=\{x\in H_i-(A\cup B\cup P): |N_G(x)\cap X_i|\le D\}.
$$
No disjointness of targets is assumed. Set
$$
 h=M(2r-1)+2k+r+2rq(D+1)+1.
$$
If each $Z_i$ has at least $h$ vertices in each half of a common
bipartition of the label universe, (2) is attainable with
$$
                           b=2rqD.                               \tag{4}
$$
A sufficient size condition is $|Z_i|\ge4h$ for every $i$ and
$2q\exp(-h/2)<1$. Indeed give each point an independent fair bit.
For $4h$ fixed candidates the probability of fewer than $h$ on a
given side is at most $3^h(2/3)^{4h}<\exp(-h/2)$ by applying Markov
to three to the power minus the count. Use a union bound.

Use one half per side. Partition its sites into batches of $r$,
with a possible shorter final batch. For a batch of size $a$, take
$a+r$ labels from each target, processing targets **in reverse
order**. Use their union as $Y_s$ for all sites in this batch.

* For target $i$ omit its own previously assigned labels on that
  side. Their number is at most $k+r\lceil k/r\rceil\le 2k+r$.
* Omit the labels already chosen in this batch and their neighbours.
  Each such label came from a later target and excludes at most
  $D+1$ points of $H_i$. This costs at most $2rq(D+1)$.
* More than $M(2r-1)$ remain. They induce a triangle-free graph
  since $H_i$ is safe, so one can choose $a+r\le2r$ independent
  labels. Each has at most $D$ neighbours in the base row.

This proves independence and (4). Each batch met by $J$ supplies
at least its number of used sites plus $r$ distinct labels per
target. For a given target its contributions across batches are
disjoint, proving (2). Labels may be reused by different targets
in different batches. No compatibility between different batches
on one side is needed.

## 3. Keeping all exact maxima excluded

Assume the simultaneous estimate of [OrderedOpenings §2](OrderedOpenings.md)
for a prefix of length $2k$. Drop its last point to form $P$.
In the notation there, weights $w$ vanish off $U$, $f$ bounds
safe weight, $e_I$ is the missing trace weight and $c>0$ the
pool weight floor. For every originally safe $F$ the old part
of an excess satisfies
$$
 |F-R|\ge (2-\epsilon)k-1-b-
 \frac{1+\epsilon}{c}(f-w(F)+e_I)+|F\cap Y(J)|.                    \tag{5}
$$
Indeed count $F$ in $D(J)$ and apply the prefix estimate. In
particular every maximal extension satisfies
$$
 f-w(S)+e_I\ge\frac{c}{1+\epsilon}
       ((2-\epsilon)k-j+d(S)-b+|S\cap Y(J)|).                      \tag{6}
$$
Both estimates refer to the same output. A finite sufficient
criterion for gain is that every maximal $S$ with $d(S)<k$
satisfying (6) even with $j=k$ and the label term dropped for
some side lies in one of the regions following (3), and §2
applies. This test only needs the list and bounds before wiring.

## 4. Either many separated responses or concentration on an earlier region

Use the maximum-order graph of [OrderedOpenings §4](OrderedOpenings.md)
in its concentrated regime. In particular $n>M(C)$, $t$ is the
optimal minimum weight of exact maxima under a probability weight
on vertices, $p=t/C$, $2-3t=O(p)$, $f=t+O(p)$, $e_I=O(p)$,
$c=\lambda p$ for fixed $0<\lambda<1/2$. Use its rows and one
prefix with $k\to\infty$, $k=o(C)$ and $\epsilon=o(1)$.
Suppose $2rqD=o(k)$ and $2q\exp(-h/2)<1$.

Start with an empty list. At each step use §2 with the list so far
and the same $P$, retaining the upper bounds for $q$ targets.
For an empty list simply use empty labels. As the output would
gain one vertex, it has an excess. Append any maximal extension
$H_i$ of its old part. By (5) every exact maximum $F$ has
$|F-R|\ge(2-o(1))k$, since the weight charge is $O(1)$.
Consequently $|H_i-F|\ge |R-F|\ge(1-o(1))k$. By (6),
$$
 1\le d(H_i)<k,\qquad t-w(H_i)\ge(\lambda-o(1))(k+d(H_i))p .
$$
By (3) the new set is separated from **all** earlier ones in
both directions with the indicated deficit bonuses. Rebuild the
wiring at each step. Only the original sets persist across steps.

Either this gives $q+1$ such sets or at some $i\le q$ all but
fewer than $4h$ points of $H_i$ lie in
$$
 A\cup B\cup P\ \cup\
 \{x: |N_G(x)\cap X_i|>D\}.                                       \tag{7}
$$
Indeed stop at the first failed size test. Region (7) was determined
**before** obtaining $H_i$. The degree bound $\Delta(G)\le C$
(each neighbourhood is safe) gives it size at most
$$
                2C+2k+(i+1)C^2/(D+1).
$$

For example take $q=r=\lfloor C^\alpha\rfloor$ for any fixed
$0<\alpha<1/3$. Choose $\alpha<\beta<1-2\alpha$ and
$2\alpha+\beta<\gamma<1$, with $D=\lfloor C^\beta\rfloor$,
$k=\lfloor C^\gamma\rfloor$. Then $h=o(C)$ by $M(2r-1)=O(r^2)$
(already from the elementary triangle Ramsey recursion).
Region (7) is $o(n)$ by the Ramsey order lower bound
$M(C)=\Omega(C^2/\log C)$ used in the preceding work. Thus early
stopping confines almost the entire new response to a previously
specified vanishing fraction of the graph. The list alternative
gives polynomially many separated responses. Neither alternative
has been excluded in an actual extremizer. In particular a sparse
ambient region can still contain a safe set of size nearly $C$.

## 5. Linear order gain on the common-response family

Use the graph in [OrderedOpenings §5](OrderedOpenings.md), with $m$
triangles on columns $A,B,D$, $m+3$ four-vertex paths and independent
groups $E_A,E_B,E_D$ of sizes $m+1,m+1,m$. Each group sees its
column and both ends of every path. The cap is $C=4m+6$.

For $1\le k\le m/2$ delete **only $k$** points of $D$. Install the
two sides of size $k$ as in §1, giving each of the $2k$ sites its
own distinct label in $E_D$. Neither base row loses any point.
The order increases by $k$.

An excess must use $j\ge1$ sites, say on side $A$ by symmetry.
It misses $A$ and $j$ labels of $E_D$. With no exterior group
used, the old contribution is at most $2(m+3)+m+(m-k)=C-k$.
Otherwise the paths contribute at most $m+3$. The combined
contribution of $B,E_B$ is at most $m+1$, and $E_A$ gives at
most $m+1$. Finally $D,E_D$ together give at most
$\max(m-k,m-j)=m-j$. The old total is at most $C-1-j$.
Equality at cap is attained by one whole new side, the opposite
column, the surviving $D$ and two nonadjacent points per path.
This proves the gain. This control is below Ramsey order and
only tests the construction. Its labels can have very high degree
into $D$, which is why §2 charges only the two rows and earlier
targets.

[Finite checks](exterior_anchors.py) recompute the actual forbidden
sets on the controls, test the batch construction with overlapping
targets and check the extension inequalities. No Lean claim is made.
