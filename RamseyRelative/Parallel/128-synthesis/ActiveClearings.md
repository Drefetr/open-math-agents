# Clearing a seed only when copies are used

Here is a direct order test for the conditional deficits in
[PacketOwners §6](PacketOwners.md) and [SeedPayment](SeedPayment.md).
It does not require small comparative payment, the record budgets
of [RainbowExpansion](RainbowExpansion.md), or a bound on any
agreement graph.

Two savings are available. The labels selected in the output can
rule out conflicts of the seed. Also the missing members of the
seed can pay for temporary omissions in that particular comparison.
One common deletion still has to work for every selection. In §4
the same family gives a strict order gain at unchanged cap and
another gain with a cap drop. The whole-neighbourhood bill for
the same seed can exceed the copy budget by arbitrarily much.

## 1. An order construction

Fix one four-clique-free graph $G$ of order $n$ and safe rank $C$.
Original safety excludes original triangles and edges with no tip.
For an originally safe set $S$ put
$$
 \delta(S)=C-\max\{|V|: V\supseteq S,\ V\text{ originally safe}\}.
$$
Use labels $X$ with integer bonuses $h_x\ge1$. Take a common
deletion $K$ outside $X$, put $U=G-K$, and fix a desired drop
$0\le j\le C$. An intrinsically safe $T$ in $U$ has active labels
$B=T\cap X$. Write $h(B)=\sum_{x\in B}h_x$.

For any seed $Y$ disjoint from $X$ with $Y\cup B$ originally safe,
let $c_Y(T)$ be the fewest points of $T-(Y\cup X)$ to omit so
the remainder can take all of $Y$ in $G$. This always exists.
The seed can include deleted points. Compute the price using the
original conflicts in $Y\cup T$, projected onto $T-(Y\cup X)$.
Every such projection is a singleton or pair since $T$ was safe
and $Y\cup B$ is safe.

For any menu of seeds the following test suffices:
$$
 \boxed{\quad h(B)+j\le
    \max_Y\{\delta(Y\cup B)+|Y-T|-c_Y(T)\}
                  \quad\text{for every such } T .\quad}          \tag{1}
$$
Take only admissible seeds in the maximum. One may separately
verify $|T|\le C-j$ for the empty-label case, automatic at $j=0$.
Adding the empty seed recovers the direct conditional rank test.
The useful direction below certifies (1) with specified nonempty
seeds and local covers.

**Proof.** The original comparison after the temporary omissions
has size $|T|+|Y-T|-c_Y(T)$ and contains $Y\cup B$. Thus the right
side is at most $C-|T|$. Replace each label in $U$ by $1+h_x$
independent twins with complete adjacency along old edges. No
four-clique is created. An output safe set projects to an
intrinsically safe $T$ in $U$ since triangles lift and a bare edge
of $U$ cannot acquire a tip. Its order is at most $|T|+h(B)$.
This proves the simultaneous output bounds
$$
               n_{\rm out}=n-|K|+h(X),\qquad
               C_{\rm out}\le C-j.                               \tag{2}
$$
Only $K$ is permanently deleted. Even the seed can change with
the comparison, and no new edges between unrelated rows are used.

At the least failing cap write $M(i)$ for maximum triangle-free
order with independence number at most $i$. For $j>0$ the explicit
output contradicts smaller-cap comparison if
$|K|<n-M(C-j)+h(X)$. At maximum order $n=L(C)$ a strict
improvement follows already when $|K|<h(X)+M(j)$ by adjoining
a disjoint triangle-free extremizer, with $M(0)=0$.

## 2. Computing a common deletion without listing safe selections

Suppose $Y$ is a fixed nonempty safe seed anticomplete to $X$.
Assume for every nonempty originally safe $B\subseteq X$
$$
                  \delta(Y\cup B)\ge a+h(B)                       \tag{3}
$$
with integer $a\ge0$. For any nonempty $A\subseteq X$ install just
its bonuses. Make a graph of singleton and pair requirements on
$V(G)-(X\cup Y)$ as follows. For every original forbidden clique
$F$ touching $Y$ put $E=F-Y$ on the list if
$$
                E\cup\{x\}\text{ is originally safe for some }x\in A.
                                                                    \tag{4}
$$
No such $F$ touches $X$ by anticompleteness. Keep the seed support
$F\cap Y$ with each record, retaining all possible witnesses.

If a selection uses any installed label, every original conflict
encountered in adjoining $Y$ is listed: its exterior was selected
with that label. This is why even a bare neighbour of the seed can
disappear entirely from the bill. For instance a point bare-adjacent
to every installed label cannot occur alongside one.

Let $D$ be any cover of the listed requirements. Assign each record
to one of its points in $D$. At each assigned point $v$ take the
union $S_v$ of the seed supports of its assigned records. Reserve
any set $I$ of used points with pairwise disjoint $S_v$. All these
points can remain in the output. Indeed, when adjoining $Y$ only
temporarily omit a reserved point if one of its assigned records
occurs in $Y\cup T$. That record uses a missing seed point since
$T$ is safe. Distinct charged points therefore cost at most $|Y-T|$.
Leave a further $\min(a,|D-I|)$ points of $D-I$ as well, charging
them to $a$. Delete just the rest of $D$. Then
$c_Y(T)\le |Y-T|+a$ on every active comparison. Use (1) at $j=0$
with label set $A$ (uninstalled labels have no bonuses).

Consequently at maximum order every such cover satisfies
$$
                |D|\ge h(A)+a+|I|.                               \tag{5}
$$
Indeed $h(A)>0$ and the deletion cost is
$\max(0,|D|-|I|-a)$. In particular the minimum cover size is at
least $h(A)+a+1$, including when the list was initially suspected
empty: an empty list would itself give a gain.

For a singleton seed with no residual pair requirements the list
for $A$ is the union of the lists for its members. Thus (5) gives
Hall's condition on $h_x$ copies of each label **after any common
veto of $a+1$ points**. Any failure gives an output by taking the
offending labels and the construction above. More generally the
same statement applies to any fixed projection of each singleton
or pair to one endpoint, since the projected union covers the
unprojected list. For this last version use one common projection
per original record across all labels.

## 3. Obtaining (3) without assuming compatible optimizers

* Given an independent $J$, choose a nonempty $Y\subseteq J$
  maximizing $q|Y|-\delta(Y)$ for integer $q\ge1$. On $X=J-Y$
  one gets (3) with $a=\delta(Y)$ and $h_x=q$ by comparison
  with $Y\cup B$. This is exactly the seed in PacketOwners.
  In its small-seed case $q|X|=\Omega(C)$, so (5) tests a linear
  number of distinct obligations on the **remaining** contacts,
  even after accounting for contacts already excluded by labels.
* For a fixed safe reference $R$ let $p(S)$ be its minimum
  omission price on insertion of $S$ outside $R$. If $Y$ maximizes
  $p(S)-|S|-\delta(S)$ on its admissible extensions in $Y\cup X$,
  then (3) holds whenever
  $p(Y\cup B)-p(Y)\ge |B|+h(B)$, with $a=\delta(Y)$.
  Subtract the two scores. The disjoint reservations in
  [SeedPayment §2](SeedPayment.md) suffice. The payment still
  uses original points, including ones subsequently deleted.

These are alternatives for certifying conditional deficits. Neither
requires a common largest extension for different label sets.

## 4. A family where the conditional clearing gains order

Use integers $t\ge4$, $q\ge t$. Adapt the paths of
[SeedPayment §4](SeedPayment.md) to one module with two nonadjacent
labels $x,z$ and one seed $y$.

* Give $y$ a neighbour $r_*$ of degree one. Add $q$ points $r_i$,
  each adjacent to all of $y,x,z$ and to its own private leaf $d_i$.
* At each label make $t$ private paths $a,b',b,a'$ (local names)
  with that label adjacent to both ports $a,a'$.
* At each of the first $t-1$ indices join the two ports of one
  path completely to the two of the other. Give the four ports
  two common neighbours $c_i,w_i$. Add $yc_i$, and put $w_i$ on
  a five-cycle with four new vertices.

There are no other edges. Exactly the joined port pairs with
$c_i$ or $w_i$ form triangles, and there is no four-clique. In
particular the spokes $r_i$ are bare neighbours of all three
specified vertices.

The cap is
$$
                    C=q+1+4t+2(t-1).
$$
The pairs $r_i,d_i$ and $y,r_*$ contribute at most $q+1$.
Each five-cycle contributes at most two. Each path contributes
at most two, at most one if its label is used. At a joined index
taking $c_i$ forces at least one path to use no ports and hence
at most one vertex. Thus those two paths with $c_i$ contribute
at most four. The last paths with their labels contribute at most
four. For a maximum $R$ take all $r_i,r_*$, all unprimed path
pairs and two alternating points of each four-vertex path left
off $w_i$. A disjoint maximum takes $y$, all leaves $d_i$, all
primed pairs and the complementary alternating points.

Every vertex occurs in a maximum. To include one label, start at
$R$, exchange the spokes for their leaves, retain only $b$ on
each path of that label, and take all $c_i$. These and the label
pay for the $t$ lost ports. One may now use $w_i$ in a maximum
pair on its cycle since one path uses no ports. Thus copying even
one vertex without changing anything else fails.

With $y$ present all $c_i$ are forbidden. Each active label costs
one point on every one of its paths. Hence for $B\subseteq\{x,z\}$
$$
       \delta(\{y\}\cup B)=(t-1)|B|,\qquad
       p(\{y\}\cup B)=q+1+t|B|.
$$
Equality in the deficit bound uses the leaves, one internal point
on each affected path and two points on all other paths. The
price counts compulsory bare neighbours in $R$ and these omissions
suffice. Thus the reference score is constant on these extensions,
and (3) funds $t-1$ extra copies at each label.

**Unchanged cap.** Install both bonuses. Only $r_*$ and the $t-1$
points $c_i$ remain in (4). Delete all $c_i$, retaining $r_*$
as the one free point. The order increases by $t-1$. Explicitly,
if a label is used, no spoke can occur. Exchange $r_*$ for $y$ if
necessary, so the conditional deficit applies. If neither label is
used, no bonus is due. The old $R$ still witnesses cap $C$ since
every joined pair retains its tip $w_i$.

**Drop one rank.** Delete $y,r_*$ and the $t-1$ points $c_i$.
If any label is used, restore $y$ for free in the original graph.
If neither is used, restore $r_*$ instead. Equation (1) applies
with $j=1$. The cap is exactly $C-1$ by $R-\{r_*\}$, and the order
gain before appending anything is
$$
                         2(t-1)-(t+1)=t-3.
$$
By comparison, deleting $y$ and clearing all conflicts touching
it outside the seed forces all its bare neighbours to be deleted.
This costs $1+q+t$ points against the same $2(t-1)$ bonuses.
The separation concerns this fixed-seed clearing, not all earlier
constructions. The family lies below first-failure order.

## 5. Scope

The conditional cover is a sufficient construction in the original
graph. It complements the exact output test of
[ConditionalCopies](ConditionalCopies.md) by supplying a way to
prove its inequalities from label exclusions. It does not show
that the expanding contacts of RainbowExpansion must give a cheap
cover in (5), or that a useful seed is always available. The
general comparison remains open. [Checks](active_clearings.py)
test actual conflicts and exact weighted output ranks.
