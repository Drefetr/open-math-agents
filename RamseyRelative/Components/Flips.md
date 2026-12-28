# Orienting both bipartite supports after adding lower contacts

Write $b=C-1$, with top, near and lower ranks $b,b-1,b-2$ on
the fixed exterior $J$. Use [the direct seven sites](../Private/Seven.md)
with rows $A,Y,A',U,V,W,T$. Keep the two original anchors and put
$Z=P-(A\cup A')$. A support is the union of the rows assigned to it.

There are two distinct issues. One can solve the component choices
for several rows **jointly**, retaining only a subfamily of maximum
deficiency. In the signed example in §4, even a single point meeting
all lower demands can make the joint choices impossible. Another
point with identical lower coverage succeeds.

## 1. Joint system

Choose the following induced bipartite subgraphs, identified with their
vertex sets.

* $L\subseteq Z$ is the support of $Y,V$. It hits every top.
* $K\subseteq P$ is the support of $U,W$. It hits every top, every
  near set missing either anchor and every lower trace contained in $Z$.
* $B\subseteq P-(L\cup K)$ supplies $T$. Choose one colour class
  in each component of $J[B]$, taking all its isolates.

It is enough to consider such $B$ when searching without restriction.
Any original solution can first drop $T\cap L$ from $T$, since those
points are already in $V$ and the only hit requiring $T$ uses $V\cup T$.
Then use $B=T$. Allowing larger bipartite $B$ makes the search over
choices of the last row part of the same system.

Orient each component of $J[L]$ and $J[K]$ into its respective two
rows. Pin every point in $L\cap K$ to $Y$, because it is forbidden
in $V$. A component with pins in opposite classes is impossible.
Duplicate every unpinned $L$-isolate and every $K$-isolate in both
of its rows. This is harmless by the support disjointness and pins.
All other components admit one flip bit each, except the pinned
components whose orientation is fixed.

Here is the complete set of remaining clauses. The word "both" permits
an isolate contributing both colours.

| Trace $I$ | One of the following events is required |
| --- | --- |
| Near missing $K$ | $I$ hits $Y$ |
| Top | $I$ hits $V$ or $I$ hits $T$ |
| Top | $I$ hits $Y$ or $I$ meets both colours of $K$ |

Indeed the last line is precisely the conjunction of the $Y\cup U$
and $Y\cup W$ tests. All other tests are already imposed on the
supports or on the anchors. This extends [Selector §1](../Bipartite/Selector.md#1-the-exact-residual-test)
by permitting the two partitions and the last row to move together.

Each clause is an OR of signed equations
$$
                         z_i\oplus z_j=c .
$$
Use one variable per flip and a common vertex 0 with $z_0=0$.
Membership of a point in one row gives an equation against 0.
For both colours use all pairs of contacts with $K$, requiring
a difference of one in actual colour. The reference colours specify
the constant $c$. Contributions fixed by pins, by duplication or by
two contacts in the same component are evaluated as constants.
Drop true clauses and false alternatives. An empty clause fails.

## 2. Exactly which clauses need solving together?

Regard each candidate equation as an undirected edge between its
two variables, including 0 if used. For a subfamily $S$ of clauses
write $r(S)$ for the graphic rank of the union of their edges,
namely the number of vertices minus the number of connected components
on the full variable set. Signs play no role in computing this rank.

**Reduction.** Choose any subfamily $D$ maximizing
$$
                       |S|-r(S)
$$
over all subfamilies, including the empty one. The full system is
solvable exactly when $D$ is solvable. Moreover any solution of $D$
extends after allowing a simultaneous flip on each component of
the graph of $D$ away from 0. All edge differences of $D$ are
preserved. In particular, when $r(S)\ge|S|$ everywhere one obtains
a solution without any search over truth assignments.

**Proof.** Contract the components of the graph of $D$. For each
subfamily $Q$ of the remaining clauses the new rank is
$$
           r(D\cup Q)-r(D)\ge |Q|
$$
by maximality. Hence choose a forest of edges in the quotient
containing one edge from each remaining clause. Starting with a
solution of $D$, orient each tree from its root, using the component
of 0 as root where present. At each edge prescribe the simultaneous
flip of the child component to make that equation hold. This solves
every clause and preserves the value of 0.

Here is a short proof of the forest selection used above. Induct
on the number of lists of candidate edges, deleting loops.
With no lists there is nothing to do. If a nonempty proper subfamily
has rank equal to its size, first solve that subfamily by induction.
Its forest spans all its edges. Contract this forest and apply
induction to the remaining lists, whose rank condition follows by
subtracting the tight rank. Otherwise choose any nonloop edge of
one list, contract it and discard the list. Every nonempty subfamily
of the remaining lists formerly had at least one unit of slack and
lost at most one unit. Induction gives the desired forest in this
case too.

In particular an inclusion-minimal unsatisfiable system $D$ must
satisfy
$$
 |D|-r(D)>|S|-r(S)\qquad(S\subsetneq D).
$$
For example a clause whose deletion lowers the rank cannot belong
to such a system. This is a necessary condition. A positive
deficiency alone is not an obstruction. The signs still matter.

## 3. The rank cost of attaching lower contacts

Suppose $K_0$ meets the support conditions except possibly the lower
rank. Let $R=Z-K_0$. Choose $S\subseteq R-B$ meeting all independent
$(b-2)$-sets in $R$. Require that $K=K_0\cup S$ still induces a
bipartite graph and that its pins on $L$ are consistent.

There are useful ways to supply $S$ without listing the lower traces.

* For any $q\in R$, use the closed neighbourhood of $q$ in $J[R]$
  if allowed. Every lower trace in $R$ is maximal there since
  $\alpha(J[Z])\le b-2$ by the anchor condition.
* More generally use $S=X\cup D$ with nonempty independent
  $X\subseteq R$ and $D\subseteq N_{J[R]}(X)$. It suffices that
  $\alpha(J[N_{J[R]}(X)-D])<|X|$. A missed lower trace could
  discard its neighbours of $X$ and gain all of $X$.
* In a signed host one can intersect the [marked contact support](../Bipartite/Support.md#1-a-bipartite-transversal-at-three-ranks)
  of any eligible anchor point with $R$. One still needs the
  disjointness, graph and pin tests.

A sufficient condition can be checked on the original clause system.
In this paragraph use a **single** colour for every $L$- and
$K_0$-isolate, giving each free isolate its own bit, so that adding
an edge need never undo a duplication. Compute §1 on $K_0$ with
the lower tests omitted. Write $c$ for the sum of

* the number of old $K_0$ components minus the number of components
  of $K$ that meet $K_0$, and
* the number of formerly free $L$ components receiving at least one
  new pin.

If every nonempty subfamily of old clauses has $r(Q)\ge |Q|+c$,
then the repaired graph exists. More precisely one need only
test $r(Q)\ge|Q|$ **in the quotient** identifying old $K_0$ bits
now in a common component and identifying newly pinned bits with 0.

Indeed these identifications come with fixed offsets from a proper
colouring of $J[K]$ and the consistent pins. They reduce graphic
rank by at most $c$. Old equations between distinct quotient
vertices remain signed equations, with possibly different signs.
Apply the forest argument after ignoring loops. Every old clause
still suffices, since enlarging $K$ can only add witnesses or
remove requirements when the old colours are respected. Choose the
orientations of components disjoint from $K_0$ arbitrarily. This
proves the sufficient test. For an exact test, recompute §1 on the
enlarged support with all new witnesses and duplications allowed.

## 4. A sharp attachment rule on genuine signed hosts

Use [Example](../Bipartite/Example.md) with $F$ the three-vertex
path, bag size $t\ge2$ and $m\ge5$. The same argument works with
[Live](../Bipartite/Live.md), including every live route and every
good signing, under the parameters of that construction. Work on
either sign $s$ and with either anchor shore. Both signed exteriors
are connected. None of the four outside regions has an independent
top transversal. All have a bipartite one.

Write $r_i$ for the indexed neutrals on the anchor shore and $w_i$
for those on the opposite shore. Thus $r_iw_j$ is an edge exactly
for $i\ne j$. Let $h_{uij}$ now denote the points in the
**opposite** module. Put
$$
   H_j=\{h_{u,s\oplus j,j}:u=0,1\},\qquad H=H_0\cup H_1 .
$$
These four points lie in the anchor union by the selected spoke
colour. They induce a matching across $H_0,H_1$ and see no indexed
neutral vertex. For index subsets $I,D\subseteq\{0,\ldots,m-1\}$
prescribe the support
$$
   K(I,D)=H\cup\{r_i:i\in I\}\cup\{w_j:j\in D\}.
$$

**Claim.** Allow arbitrary $Y,V,T$ and arbitrary splitting of this
support into $U,W$. A direct repair exists with $U\cup W=K(I,D)$
exactly when
$$
  |I|\ge2,\qquad
  \bigl( |D|=1\text{ and }D\subseteq I\bigr)
    \quad\text{or}\quad
  \bigl( |I|=2\text{ and }D=I\bigr),
$$
where the first inequality applies throughout.

**Lower rank.** Every exterior trace at the three ranks has exactly
one represented neutral shore. For a lower trace in $Z$ this must be
the opposite shore. Otherwise it misses $m>2$ indexed points. Also
its opposite module core must lose at least two from the bound 32.
At a smaller loss a surviving triangle at an anchor would supply a
chosen-sign anchor contact in the trace, by the core calculation in
Example §2. This uses the independence of the trace on the chosen
sign. The two losses are therefore spent and **every $w_j$ is
present**. Lower witnesses in $Z$ exist by Example §3. Since
$H$ and all $r_i$ are in the anchor union, the exact lower test is
$D\ne\varnothing$.

**Necessary component condition.** Some bag is wholly missed by
$Y$, since adjacent bags are completely joined and $Y$ is
independent. Use its displayed top from Example §3 on the
anchor shore. This top is contained in the anchor union plus
that bag, and therefore misses $Y$. Its intersection with $K$
is exactly the $r_i$ for $i\in I$. There must be at least two
of them by the near test with $Y$ after deleting one point.
They must collectively appear in both colours.

If some $j\in D-I$ exists, $w_j$ sees all these $r_i$, forcing
them to one colour without duplication. Thus $D\subseteq I$.
When $|I|\ge3$ and $|D|\ge2$, two distinct $w_j$ have a common
neighbour among the $r_i$, and each $r_i$ sees at least one of
them. This again forces a single colour.

**Sufficiency.** For $D=\{j\}\subseteq I$, assign $r_j,w_j$
one colour and the other $r_i$ the other. For $I=D=\{j,k\}$
assign $r_j,w_j$ one colour and $r_k,w_k$ the other.
Use $H_0,H_1$ as the two colours on $H$. All tops with anchor
neutral shore hit both colours through the $r_i$. A near set
there misses at most one indexed point. With opposite neutral
shore a top has its core full and hits both $H_j$, and a near
set hits at least one by the core argument. Thus $K$ meets every
near set. For $Y$ use one point of the middle bag, for $V$ one
point in each end bag and for $T$ another middle point. Every top
contains a whole bag. Hence both $Y\cup V$ and $V\cup T$ cover
the tops. All required disjointness conditions hold.

For instance fix $I=\{0,1\}$. With $D$ empty the upper tests work
but the lower test fails. Adding either $w_0$ or $w_1$ repairs
the graph. Adding $w_2$ instead hits **exactly the same lower
traces**, yet no choices of the other rows work. Even a larger
support can be worse, as adding $w_2$ after $w_0$ also fails.
The obstruction is to a specified support. The family does admit
a repair with the original anchors.

## 5. Splitting a common core and the outside support in one step

Use [Gadget §4](Gadget.md#4-a-direct-repair-without-component-conflicts)
with a minimal bipartite outside transversal $L$ and the intersection
$D$ of all maximum independent sets of $J[P-L]$. Recall why this
core is anticomplete to $L$. Each $\ell\in L$ has a private top.
Removing $\ell$ from it gives a maximum in $P-L$ since $L$ hits
every top. Thus $\ell$ avoids all of $D$.

Choose a partition $L=Y\sqcup V$ by flipping its components,
and independently choose $D=R\sqcup T$. Set $U=W=Y\cup R$.
There is a direct repair of this form exactly when these
requirements can hold **simultaneously**.

* Each top meets $V\cup T$.
* Each near set and each lower trace in $Z$ meets $Y\cup R$.

Indeed these are the last top test and the near test with $Y$,
plus the lower test. Meeting every near set implies meeting
every top, and all row disjointness and independence conditions
hold by construction.

Give every component of $J[L]$ one flip bit, now including
isolates, and each member of $D$ a separate bit. The requirements
are ORs of single-bit literals only. Discard a requirement meeting
both classes of some $L$ component, and remove duplicates and
clauses containing another clause's entire list of literals.
For a remaining family $Q$, let $n(Q)$ count the distinct
components of $J[L]$ and individual labels of $D$ used by $Q$.
Then §2 applies with $r(Q)=n(Q)$, because every equation edge has
one endpoint 0. A maximum-deficiency subfamily is enough to decide
the joint partition problem. In particular $n(Q)\ge|Q|$ everywhere
is sufficient, with no separate trial of the component orientations.

## Reproduction

Run `python3 -B RamseyRelative/Components/flips.py` at repository
root. [The replay](flips.py) checks all 79,157 systems of one
through three distinct clauses of length one or two on three
flip bits and 0, allowing either sign on any edge. It checks
preservation of the attainable differences on all 249,900
maximizing subfamilies. Separately it reuses the previous
colourable host constructor for $m=5$ and $t=2,3$, inspecting
the returned frame because the constructor exports no graph.
For each $t$ it checks 4,096 orientation and support combinations,
340 successful. It verifies the induced matching and crown edges,
the actual top and lower witnesses and all successful row
compatibilities. The general live and cap arguments are paper
proofs, with no finite sender instance assumed.
