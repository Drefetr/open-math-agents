# Disjoint blockers for a prescribed safe set at all return depths

There is a way to choose the deleted shore **during** the search
for a return. It uses neither a partition optimizer nor a
frequency hypothesis. The output is a smaller-cap deletion or
one packing with a lower bound on **every order statistic** of
the numbers of records assigned to the prescribed points.

Use one four-clique-free $G$ of safe rank $C$ and order $n>M(C)$
at the least failure. Safety excludes bare edges (no common
neighbour) and triangles. Put $B_i=n-M(C-i)$, where $M(c)$ is
the largest triangle-free order at independence at most $c$.
A deletion of fewer than $B_i$ vertices leaving intrinsic rank
at most $C-i$ gives the contradiction.

## 1. Result in the original graph

Prescribe **any** safe set $S$ of size $p>0$. For each triangle
having two vertices in $S$, assign its third point as a charge
to either of the two, arbitrarily and before the proof. The
choices may differ even for triangles on the same edge.

There is one packing of the following records for labels $x\in S$.

* A singleton $a$ on a bare edge $xa$.
* Three resources $a,b,w$ with triangles $xab,wab$. This is
  an induced diamond, with $x$ a tip.
* A singleton $a$ for a triangle $xya$ with $y\in S$, charged
  to $x$ as prescribed.

All resource sets are pairwise disjoint, including at the same
label. The companion $y$ in the third case is a label, not a
resource. Each record has an actual selection witnessing it
as specified below. No simultaneity of distinct selections is
assumed.

Sort the final loads $k_1\le\cdots\le k_p$ without prescribing
which label has which position. Then simultaneously
$$
 \boxed{\quad 1+k_j\ \ge\ \frac{\sqrt j}{648}
       \min_{j\le i\le p}\frac{B_i-i}{i^{3/2}}
           \qquad(1\le j\le p).\quad}                              \tag{1}
$$
In particular $1+k_j=\Omega(j/\log(j+2))$. Indeed
$B_i\ge M(i)+1$ by disjoint union, $M(i)\ge2i$, and
$M(i)=\Omega(i^2/\log(i+2))$ by
[classical Ramsey growth](RankLoss.md). The function
$\sqrt i/\log(i+2)$ is increasing for all sufficiently large $i$.
No monotonicity of consecutive jumps is used.

**Protecting the labels.** In (1) some resources may themselves
be other labels. There is a second packing avoiding **all** of
$S$ and an arbitrary additional set $D$ of $d$ vertices outside
$S$. Replace $B_i-i$ by $B_i-p-d$ and start at any index $j_0$
with $B_{j_0}>p+d$. For example at $p=C$, $d=0$, this gives
$\Omega(j/\log(j+2))$ records at each sorted position
$j\ge K\sqrt{C\log(C+2)}$ for a sufficiently large constant $K$.
In particular, outside $o(C)$ labels the bound holds and the
whole packing consumes $\Omega(C^2/\log C)=\Omega(n)$ distinct
outsiders. Here $n\le M(C-1)+C+1$ by a closed-neighbourhood return.
The same linear consumption holds with a sufficiently small
fixed fraction of $n$ forbidden, using just $j\ge C/2$.

For an independent $S$ the third type is absent. More generally
order the labels arbitrarily and charge every two-label triangle
to its later endpoint. Then every third-type record uses an
earlier companion. The theorem works for each such prescription,
with a possibly different packing.

## 2. The return oracle

Use either $E_X=X$ or $E_X=S\cup D$ consistently, for nonempty
$X\subseteq S$. Write $e_i=|E_X|$ when $|X|=i$. Given any set
of already occupied resources $W$, delete
$$
                        Z=E_X\cup W .
$$
If $|Z|<B_i$, either this is a smaller-cap reduction or there is
an intrinsic selection $T$ of size $C-i+1$ in $G-Z$. The latter
selection is safe in $G$ upon restoring vertices. Since $X$
is safe, $T\cup X$ of size $C+1$ must contain a crossing conflict.

A bare edge gives the first record with $a\in T$. A triangle
with two points $a,b$ in $T$ gives the second. Indeed $ab$ must
have a tip $w$ in $G-Z$, necessarily outside $T$. A triangle
with two points of $X$ gives the prescribed third record with
$a\in T$. Each record belongs to a label in $X$ and avoids $W$.
The proof stores $X,Z,T$ with every inserted record. In
particular the tip $w$ is available **after** deleting all the
resources protected in that query. In the protected version
every $T$ survives omission of the whole prescribed set.

There is a useful stronger choice. If a selection of size
$C-i+h$ is available for some $1\le h\le i$, insertions may
be restricted to one of at least $h$ distinct **charged labels**
on this same selection. Otherwise removing all charged labels
from $X$ would leave a safe excess. This counts labels, without
asserting that their resources are disjoint.

## 3. Balancing by replacing at most three records

Fix $j_0$ so $B_i>e_i$ for $j_0\le i\le p$ and put
$$
 h_j=\sqrt j\min_{j\le i\le p}(B_i-e_i)/i^{3/2}.
$$
Start with no records. At each step sort the labels by current
load and choose $j\ge j_0$ minimizing $(1+k_j)/h_j$. If the
minimum is at least $1/648$ we are done. Otherwise write
$\theta=1+k_j$ and take $X$ to be the first $j$ labels.

Protect exactly the resources of labels with load **less than**
$6\theta$. Their number of labels is at most $36j$. Indeed
if position $l\ge j$ is protected, minimality gives
$$
 6\theta\ge 1+k_l\ge\theta h_l/h_j\ge\theta\sqrt{l/j}.
$$
The first inequality uses integral loads. Hence their union $W$
has size at most $648j\theta$. By the failed test
$$
 |Z|\le e_j+648j\theta < e_j+jh_j\le B_j .                        \tag{2}
$$
This is the only Ramsey query required at the step. One can
also apply the actual union test $|E_X\cup W|<B_j$ directly.

Use §2. Unless the deletion succeeds, insert the offered record,
discarding every old record it intersects. At most three disappear,
all at labels of load at least $6\theta$. The recipient had
load at most $\theta-1$. Use the potential
$$
                  \sum_{x\in S}\sum_{a=1}^{k(x)}1/a .
$$
The gain is at least $1/\theta$. Even if all three losses hit
a single donor, their sum is at most $3/(6\theta-2)$, leaving
a net gain of at least $1/(4\theta)$. The potential is bounded
by $p(1+\log(n+1))$, and $\theta\le n+1$. This gives a polynomial
number of oracle calls. Finding a large intrinsic selection or
certifying that none exists is **not** claimed polynomial.
The argument proves the packing in a first failure and gives
the stated deletion alternative without enumerating demands.

**Use the union rather than the constant.** In fact, keep
testing every prefix $X$ of size $j$ with $\theta=1+k_j$,
protecting the same low-load resources. Make a move whenever
$|E_X\cup W|<B_j$. At termination, barring a reduction, the
same packing satisfies
$$
 B_j-e_j\le |W-E_X|\le\sum_{x:\ k(x)<6(1+k_j)}
                         \sum_{Q\ {\rm assigned\ to}\ x}|Q|          \tag{3}
$$
at every tested position. Equation (1) follows by applying
the minimizing-index argument to (3). This version counts
singletons at unit cost. At $j=p=C$ in the protected version
with $D$ empty, (3) forces the records to cover **every**
outsider. This last fact alone is cheap since maximality
already gives each outsider a singleton charge. The constraint
is to do it while satisfying the intermediate depths.

## 4. Limiting how far the witnesses fall below the cap

The entire argument allows replacing $B_i$ everywhere by
$B_{b_i}$ for arbitrary integers $1\le b_i\le i$, subject to
positivity on the tested suffix. Ask for $C-b_i+1$ points in
§2. The excess is now $i-b_i+1$. This gives a single packing
whose retained witnesses were all found at the chosen depths,
even though the insertions can come from different steps.

For example take $p=C$, protect all labels, and set
$b_i=\min(i,b)$, where
$\sqrt{C\log(C+2)}\ll b\le C/2$. Start at $\lceil C/2\rceil$.
Every label in the upper half has
$$
          1+k_j=\Omega(B_b/C)=\Omega(b^2/(C\log(b+2)))
$$
in the sense of lower bounds, with **every** stored selection
of size $C-b+1$ in the graph missing all $C$ labels. At any
query at least $j-b+1$ labels are charged on the same selection.
One may also forbid a common $D$ with $C+|D|\le B_b/2$.
Thus even a sublinear deficit gives an unbounded number of
physically disjoint obstructions per label on a linear set of
prescribed candidates. No assumption that an ambient maximum
remains intrinsic after deleting itself is involved.

## 5. One nested family of actual return regions

In the protected version fix $1\le b\le p$. Take all records
witnessed on intrinsic selections of size at least $C-b+1$ in
$G-(S\cup D)$, allowing every spare tip in that graph. For a
pair charge require both labels in $S$, with the same prescribed
orientation as before. Starting empty, insert any such record
for a label of load $k$ whenever all records it meets belong to
labels of load at least $6(k+1)$. The same potential proves
termination. This is a stronger stopping rule than just
testing the Ramsey budget. For $j\ge b$ it still enforces (3)
with $B_b$ in place of $B_j$, since the query on a further
deletion supplies an allowed insertion.

At termination, for every positive integer $t$ put
$$
 X_t=\{x:k(x)<t\},\qquad
 R_t=V(G)-(S\cup D)-\bigcup_{k(x)<6t}\bigcup_{Q\text{ at }x}Q.
$$
Thus $R_t$ consists of all unused outsiders and all resources
of labels with load at least $6t$, excluding the veto $D$.
For **every** intrinsic $T$ in $G[R_t]$ of size at least
$C-b+1$, the union $T\cup X_t$ is safe in $G$. Indeed a conflict
would give by §2 an allowed record on $R_t$ for a label of
load at most $t-1$. Even the spare tip can be taken in $R_t$.
All donors it meets have load at least $6t$, contrary to
termination. Consequently
$$
 s(G[R_t])\le C-\min(b,|X_t|),\qquad
 |R_t|\le M(C-\min(b,|X_t|))\quad(X_t\ne\varnothing).                \tag{4}
$$
In particular, at $b=p=C$ **all** intrinsic selections qualify
(the empty one works too). Every outsider outside $D$ is used,
by taking $t$ larger than every load. If $u$ labels have load
at least $t$, then the resources assigned to labels of load
at least $6t$ have intrinsic rank at most $u$ and total order
at most $M(u)$ when $u<C$. All of these returns coexist as
statements about the same packing. No compatibility of
independently chosen maxima is used.

For $b=C$ and $p=C$ the stopping test needs only the bare edges,
diamonds and oriented triangle charges in the permitted region.
A singleton or the supported pair already supplies the required
selection. In this case the construction is polynomial even
without a rank oracle. The smaller $b$ version controls actual
large witnesses at the cost of a stronger oracle.

## 6. A direct falsification test

For the protected version, collect all possible record resources
for labels in a prescribed $i$-subset $X$, allowing only
witnesses in $G-(S\cup D)$ of size at least $C-b_i+1$ and
using the prescribed charges. It suffices to allow **all**
intrinsic selections there, since a selection from a further
deletion remains safe when vertices are restored. For diamonds
keep every possible surviving spare tip. A transversal $W$
of these resources with
$$
                  |S\cup D\cup W|<B_{b_i}
$$
certifies a smaller-cap deletion by §2. In particular a
charge rule can be chosen to minimize the obstruction, even
with knowledge of the proposed transversal. The balancing
argument shows what must persist if this test always fails.

For clarity, a selection returned by a later query need not
contain any endpoint from an earlier one. The packing certifies
physical disjointness and stores the actual witnesses separately.
An unconditional affordable transversal, or a common way of
exploiting these witnesses to recover order, is still missing.

[Checks](balanced_blockers.py) test all three record types,
the same-donor loss, actual support after deletion, the
balancing and deletion alternatives with local price tables,
and the nested returns on actual selections.
