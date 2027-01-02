# Force the matching without deleting the pool

The cost of forcing the [SharedBlockers](SharedBlockers.md)
matching can depend only on the vertices that actually spoil
the proposed contacts. Keep the other labels and forbid their
selection with one new vertex. At maximum order this gives a
**full** matching on one maximum, even for a pool of size $C$.
One interfering marked vertex can be removed for free in this
test. For more removals the price depends on the actual rank of
the graph before installing the veto.

## 1. The price

Take one four-clique-free graph $G$ of maximum order $n=L(C)$
at a least failure $L(C)>M(C)$, minimizing marks at this order.
Safety excludes triangles and bare edges (edges with no tip).
Let $A$ be any independent set of $r$ labels. Delete $X$ of
size $k$, allowed to meet $A$. Keep $R=A-X$ in the graph.
Install any missing edges off $A$ that are jointly bare in
the resulting $H$ on $V(G)-X$. In particular any common
neighbour of the ends of an addition in $G$ must be in $X$.
Let
$$
 c=s(H)=C-a,\qquad U=V(H)-R,\qquad
 h=\max\{|T|:T\subseteq U,\ T\text{ safe in }H\}.
$$
Assume $c>0$. Here **all retained labels still supply tips**
in computing $h$. Write
$$
 \gamma(a)=
 \begin{cases}
 n-M(C-a)&a>0,\\
 1&a=0\text{ and }X\text{ meets a marked edge},\\
 0&\text{otherwise}.
 \end{cases}
$$

**Theorem.** Set $l=a+k-\gamma(a)$. Then
$$
          0\le k-\gamma(a),\qquad C-h\le l.                      \tag{1}
$$
In particular a selection of size $C$ off **all** labels exists
if $X$ is empty or consists of one marked vertex. In the latter
case $a=0$, since $n-M(C-1)\ge3$ by disjoint union with an edge.

**Proof.** For $a>0$ smaller-cap comparison gives
$|H|\le M(c)$, proving the first inequality. At $a=0$ it is
immediate. Add $m=k-\gamma(a)+1$ independent sites each seeing
precisely $R$. They have only bare contacts. The exact cap is
$\max(c,h+m)$, since all sites can be taken on any selection
avoiding $R$. For $a>0$ the order is $M(c)+1$, so this cap
exceeds $c$. For $a=0$ the order either exceeds $n$, or equals
$n$ with strictly fewer marks, since the additions made no
triangles and a mark was lost. Again $h+m>c$. This proves (1).

Equivalently if the required avoidance fails, the construction
itself gives the smaller-cap contradiction, order gain, or mark
descent. A bound independent of $a$ is $l\le k$ and even
$l\le k-1$ when a mark is lost, since $\gamma(a)\ge M(a)+1$
for $a>0$.

## 2. What is simultaneous

At each label $i\in A$ list the original bare neighbours in
$U$ as singleton records. Also list every original edge in
$N_G(i)\cap U$ supported in $H$. This includes supports in
$R$, even when those vertices are forbidden in the selection.
No installed bare contact can support another edge.

Fix **one** size-$h$ selection $T$ in (1). For each record
contained in $T$ project to any one of its points. In the
bipartite graph of projected label contacts,
$$
          \nu\ge r-(C-h)\ge r-l.                                \tag{2}
$$
Indeed deleting the point side of any vertex cover from $T$
and appending all labels outside its label side gives an
originally safe set. This uses also the labels in $X$. Every
original conflict with a returned label would have been listed
since a selected edge requires an actual tip in $H$. König's
theorem proves (2). The same $T$ works for all projections.
At zero loss the matching saturates every label. The forbidden
labels may be essential as tips, but the matching points avoid
them all.

For example partition projected points into independent classes
as in SharedBlockers. If a triangle-free template on these classes
is installed completely with all its contacts bare **in $H$**,
some independent set of classes must support matching rank at
least $r-l$. At positive rank loss $a$ the bound pays only for
the order missing from $M(C-a)$ in addition to $a$ itself.
If instead using the partial-cell construction, test eligibility
with tips in $R$ too. All its local lemma estimates persist,
as a formerly eligible pair spoiled by $R$ is simply omitted.
Its weighted common-neighbour conclusion then applies to the
matching in (2), with middle points allowed in $R$.

This is a trade. Deleting the entire pool need not leave that
many live records. The old test still applies to installations
that require those missing supports to disappear.

## 3. A common rectangle of paths through actual blockers

Here is a direct use that does not require an asymptotic scale
or a bound on the number of classes. Partition $A$ into $I,J$.
Choose disjoint sets $P,Q\subseteq U$, each independent in $G$.
Suppose every listed record at a label of $I$ meets $P$, and
likewise for $J,Q$. In testing this hypothesis use $G-X$ as
the support graph. Install all missing pairs across $P,Q$ with
no common neighbour in $G-X$. One addition cannot form a
triangle by the test and two incident additions have independent
opposite ends. No three can form a triangle. The lists therefore
remain valid.

Now one selection supplies distinct representatives of at least
$r-l$ labels with at least $|I|-l$ on the left and $|J|-l$
on the right. **Every cross pair** of representatives has a
common neighbour in $G-X$. A missing pair without one would
have been joined by a bare contact. An old adjacent pair needs
a tip by selection safety. The statement holds for every
projection onto the designated sides. If no label sees both
sides, all these middle points are outside $A$ and we have
actual length-four paths between the corresponding labels.

In particular take independent unmarked labels with the
neighbourhood unions of the two sides disjoint and individually
independent. At $X=\varnothing$ the whole rectangle is compulsory.
After removing **any one marked vertex** the whole rectangle
is compulsory again on surviving representatives, by mark
descent. More generally the loss is at most $k$ after arbitrary
deletions, improving to $k-1$ if any mark was hit. Representatives
can change with the deletion. This holds for every such cut
of the original graph. For example no marked vertex can meet
all length-four paths between two such unmarked labels.

### Packing the rectangles

In the unmarked case put $m=\min(|I|,|J|)\ge8$. There is
a family of at least $m^2/160$ length-four paths between the
sides with distinct label pairs, distinct ordered pairs of
representatives and at most $b=\lfloor m/4\rfloor$ uses of
**any** vertex. The three internal vertices cannot be labels,
since no label sees both sides and the representatives are off
the pool.

Start empty. Set aside any vertex on reaching $b$ uses.
While fewer than $m/4$ vertices are set aside, apply the
rectangle guarantee with just the set-aside internal vertices
deleted. Omit the set-aside labels from the resulting matching.
Both sides still have more than $3m/4$ distinct representatives.
Fix one left representative with its matched label. Fewer than
$b$ right representatives were paired with it, and fewer than
$b$ right labels were paired with its label. Thus one can
choose a partner fresh in both respects and any surviving
common neighbour. This adds a new path, and the finite supply
of ordered pairs forces termination. With $p$ paths at most
$5p/b$ points are set aside, proving the claim since
$b\ge m/8$. Earlier paths
may come from different maxima. At each step the entire
available rectangle comes from a single selection.

## 4. Separating the two prices

Use $r\ge3$ disjoint bare edges $a_i x_i$, taking all $a_i$
as labels. The cap is $r$. Install $x_1x_2$. After deleting
all labels the cap is $r-1$, so even the full disjoint Ramsey
credit $M(1)=2$ cannot repay $r$. Instead retain all labels
and install one site on them. Every selection avoiding them
has size at most $r-1$. The original matching still bounds
selections without the site. This gains one vertex.

The marked one-point version also permits an addition impossible
with all vertices kept. Add a vertex $v$ with neighbours
$x_1,x_2,z,w$, where $z,w$ are fresh and adjacent. Add no
other edges. Now $x_1x_2$ has the common neighbour $v$ before
deletion. The cap is $r+2$ by the matching and the triangle,
attained on the labels and $z,w$. Delete $v$, install $x_1x_2$
and the same site. The remaining $zw$ is bare. Without the
site the cap is at most $r+1$, and with it at most $r+1$.
Order is unchanged and every mark is gone. Deleting all labels
and $v$ instead leaves cap $r$, so disjoint credit $M(2)=5$
falls short for $r>4$. These controls illustrate the constructions
below extremality. They do not assert failure of every other
opening or every use of smaller-cap comparison.

[Checks](retained_veto.py) exercise the prices, projections,
retained tips and common rectangle. The unresolved case includes
contacts spoiled by many different labels and rectangles whose
middle points are robust to every affordable deletion.
