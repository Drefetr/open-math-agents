# Why forcing a whole lower trace with singleton projections fails

Use the [seven-site notation](../Bipartite/README.md) on one sign.
Put $B=A\cup A'$, $Z=P-B$ and $\alpha(J)=b=C-1$.
Tops, near sets and lower traces have sizes $b,b-1,b-2$.
A projection is an intersection with $Z$. An outside transversal
hits every top of $J$ and is contained in $Z$.

One idea for an obstruction is to force $2(b-2)$ outside labels
forming a matching by singleton top projections. Then any two
independent outside rows $Y,V$ jointly hitting the tops must each
contain an entire lower trace. The one in $V$ cannot meet $U\cup W$.
The actual anchor degree budgets exclude this mechanism, and more
generally bound how far forced rows can go towards a lower trace.
The same argument gives a positive repair with $U=W$.

## 1. An additive loss from unmatched points

For any induced region $Q\subseteq P$, put $r=\alpha(J[Q])$ and
let $D_Q$ be the intersection of all independent $r$-sets in $Q$.
Take an independent $S\subseteq Q$ maximizing
$$
          d=|S|-|N_Q(S)|.
$$
Then $d\ge\max(0,2r-|Q|)$ by the empty set and by a maximum
independent set. There is a set $M\subseteq D_Q$ of size $d$
such that for every independent $I\subseteq Q$,
$$
                |M-I|\le r-|I|.                                \tag{1}
$$

**Proof.** Match $N_Q(S)$ into $S$ along edges. Hall's condition
holds since a subset $R$ with fewer than $|R|$ neighbours in $S$
would let us remove those neighbours from $S$ and lose at least
$|R|$ points of its neighbourhood. This would increase $d$.
Take $M$ to be the unmatched points of $S$. The independent set
$(I-(S\cup N_Q(S)))\cup S$ gains at least $|M-I|$ points.
Each removed neighbour is matched to a different point of $S-I$
outside $M$. This proves (1) and also the inclusion in $D_Q$.

For $Q=B$ one has $d=2r-|B|$. Indeed $J[B]$ is bipartite
and the region outside $S\cup N_B(S)$ has an independent set
of at least half its order. Adding it to $S$ gives the other
inequality. The full core $D_Q$ can be larger than $M$, but
(1) need not hold with the full core.

## 2. Mandatory contacts and three ranks

Suppose an outside transversal exists. Then
$\delta=b-\alpha(J[B])\ge1$. Apply §1 in $B$, giving
$m=|M|=2b-2\delta-|B|$. For any independent trace $I$ of
size $b-j$, $j=0,1,2$, write $X=I\cap Z$. Then
$$
      |M\cap N_J(X)|\le |M-I|\le |X|+j-\delta .                \tag{2}
$$
In particular every projection with $|X|+j=\delta$ is anticomplete
to **all** of $D_B$, because $I\cap B$ is maximum there.
Write $L_0$ for the union of these projections. We have
$$
          \alpha(J[L_0])\le b-|D_B|\le b-m,                     \tag{3}
$$
by adding the whole independent core.

Every lower trace $Q_0$ lying in $Z$ must see at least $m-2$
distinct points of $M$, since we can adjoin all the others.
Consequently, if projections $X_i$ from ranks $b-j_i$ cover
$Q_0$ then
$$
                  \sum_i (|X_i|+j_i-\delta)\ge m-2.             \tag{4}
$$
The projections may overlap. More precisely their neighbourhoods
in $M$ have to cover all but at most two labels. For a cover by
singleton and doubleton top projections with $\delta=1$, at least
$m-2$ doubletons must be used. Each such doubleton may see at
most one point of $M$. They must account for at least $m-2$
different neighbours there. A near projection of size one
also has budget one, even when it is not in any top projection.

### The actual degree budget

Assume simultaneous absence of independent outside transversals
on both signs and both shores, as in the question. In each sign,
every endpoint of a missing cross pair has a shared centre on
that pair. Otherwise its row would be a top transversal disjoint
from both rows on the opposite shore by the retained matching.
Thus each anchor has at least one marked exterior spoke of the
opposite sign. Every ambient neighbourhood is safe by K₄-freeness.
Each anchor already sees the root and two cross vertices, so
$|A|,|A'|\le C-4=b-3$.

More precisely, if $e$ is the sum of the two opposite-colour
marked exterior spoke counts and $o=|A\cap A'|$, then
$$
                |B|\le 2b-4-e-o,\qquad e\ge 2.
$$
When any singleton top projection occurs, $\delta=1$ and
$m\ge2+e+o\ge4$. The union of all forced singleton labels has
rank **at most $b-4$** by (3). No subset of it can be a lower
trace. A lower trace covered by singleton and doubleton top
projections requires at least $e+o$ distinct doubleton charges
in (4).

There is a further coupling across signs on each shore. At a link
vertex $w$ let $E$ be its bare exterior contacts and $X_0,X_1$
its two marked exterior contact sets. For either sign $s$, $E$
cannot hit all its tops, since $E$ is outside the opposite shore
and independent. A top missing $E$ must form an ambient triangle
at $w$, since otherwise $w$ and the root can be inserted safely.
Its exterior edge has sign $1-s$. Hence $G[X_0\cup X_1]$
has edges of both signs, giving at least three marked contacts.
Thus $e_0+e_1\ge6$ for the two orientations of the same anchor
shore under sign reversal. If both have singleton projections,
on at least one sign $m\ge5$.

If all common contacts across the shores have the same colour
on both spokes, each $X_s$ has at least two points. Otherwise
write $X_s=\{x\}$. Every top on sign $s$ missing $E$ must then
contain an opposite spoke $y$ with $xy$ also opposite, by the
same triangle argument. All these possible $y$ form an independent
set even in the host since they are common neighbours of $w,x$.
They have no host edges to $E$ by bareness at $w$. The
same-colour assumption keeps them outside the two opposite
anchor rows on sign $s$, and $E$ is also outside. Their union
with $E$ gives the forbidden independent outside transversal.
Thus in this case $e\ge4$ on **every** orientation.

## 3. Minimal bipartite transversals

Take any inclusion-minimal outside transversal $L$ with $J[L]$
bipartite. This is available by trimming any successful outside
bipartite support. Write $L=Y\sqcup V$ in any proper two-colouring.
With $Q=P-L$ one has $\alpha(J[Q])=b-1$. The upper bound holds
since $L$ is a transversal. For every $\ell\in L$ there is a
private top meeting $L$ only at $\ell$, giving the lower bound.
It also shows that $D_Q$ is anticomplete to all of $L$.

Let $g=|Z-L|$ and $d=|M|$ from §1 on this $Q$. Then
$$
        d\ge2b-2-|B|-g\ge 2+e+o-g .
$$
Each independent part of $L$ has size at most $b-|D_Q|$, by
adding $D_Q$. Thus a part containing a whole lower trace forces
$g\ge e+o$. This result is independent of whether any singleton
top projections occur. It applies to the trimmed support, and
does not assume that a successful seven-site repair would remain
successful after trimming.

**Degree refinement.** Put $D=D_Q$. All its neighbours in the
exterior are in $Q$ and none belongs to any maximum there.
Removing $N_J(D)$ from $Q$ preserves the maxima and their
intersection. Applying §1 on this smaller region gives
$$
          |D|\ge 2+e+o-g+|N_J(D)|.
$$
If a part of $L$ contains a lower trace, $|D|\le2$. For a
nonempty $D$ this forces $g\ge e+o+\delta(J)$, where $\delta(J)$
is the minimum degree. For empty $D$ the inequality gives
$g\ge e+o+2$. In particular the common necessary bound is
$$
                  g\ge e+o+\min(2,\delta(J)).
$$
On a connected exterior it improves the previous bound by at
least one point. A failure of the original-anchor seven-site
test alone does not imply connectedness.

## 4. A direct repair without component conflicts

In the situation of §3 put $D=D_Q$. Partition $D=T\sqcup R$
and try the rows
$$
          A,\quad Y,\quad A',\quad Y\cup R,\quad V,\quad
          Y\cup R,\quad T.
$$
The two copies of $Y\cup R$ are independent and allowed on both
sites. Every point of their union is isolated within it. This
makes the component-colouring conditions automatic as soon as
the following **exact** requirements hold.

* $T$ hits every top missing $V$.
* $R$ hits every near set missing $Y$.
* $R$ hits every lower trace in $Z$ missing $Y$.

Indeed $Y\cup R$ then hits every near set and hence every top.
Conversely the near test with $Y$ itself requires the second
condition since $Y\subseteq U\cup W$. The other two are exactly
the remaining top and lower tests. Thus one can test a partition
of the common core with just these three families. For the first
family each top meeting $Y$ just once contains all of $D$ and
only requires $T$ to be nonempty.

**Sufficient bound before partitioning.** For each of the three
families in order compute the maxima
$$
   p=\max |I\cap Y|,\qquad q=\max(1+|I\cap V|),\qquad
   h=\max(2+|I\cap V|),
$$
using zero for an empty family. If $d\ge p+\max(q,h)$, a
partition as above exists. Put $p$ labels of $M$ in $T$ and
the rest of $D$ in $R$. By (1) the three families miss at
most $p-1,q-1,h-1$ points of $M$, respectively, whenever
nonempty. If the first family is nonempty, every member must
meet $Y$ since $Y\cup V$ hits all tops. Thus all tests pass.
The lower family is automatically empty if $g+|V|<b-2$, as
its members are contained in $(Z-L)\cup V$.

### A connected abstract example

Let $D,H$ be independent sets of sizes $n,n-2$ with $n\ge3$,
and let $y,v$ be two additional points. Join $H$ completely
to $D\cup\{v\}$ and add $yv$, with no other edges. Here
$b=n+1$, and the only tops are $D+y,D+v$. Partition $D$ into
a singleton anchor and its complement. These anchors jointly
hit the near sets, and $L=\{y,v\}$ is forced by the projections.
No independent outside transversal exists. With $Y=\{y\}$,
$V=\{v\}$, the only outside lower trace is $H+y$.

The full core in §3 is $D$ but its additive loss $d$ is only
two. The sufficient bound asks for three, since the first
family has $p=1$ and the second $q=2$. The exact test succeeds
with $T$ any singleton of $D$. This shows why one should retain
the full core for assigning the rows. This example concerns
abstract exteriors only.

## Reproduction

Run the accompanying [gadget.py](gadget.py) with Python 3.10+
and assertions enabled. It checks (1) for every labelled graph on
four through six points, every maximizing set and every saturating
matching. On triangle-free graphs in this range it checks the
projection and core bounds for all admissible anchor unions.
When outside independence fails it tries every minimal transversal,
every bipartition and every core partition, and checks all
successful output graphs directly, using one representative pair
per anchor union. It obtains 4,320 repairs including 1,440 with
nonempty outside lower families before the $Y$ filter. The last
control tests the example at $n=3,4,5$.
