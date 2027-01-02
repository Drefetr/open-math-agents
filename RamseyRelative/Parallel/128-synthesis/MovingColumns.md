# Moving a common set of contacts to every test site

Both growing obstructions in [HeavyAssignments](HeavyAssignments.md)
can be repaired on the same openings, keeping even the same
assignment of colours. We move a subset of the old contacts.
The new risk is a large selection using **no** site.

For a complete bare cut the exact choice is an interval problem
on the sets of available vertices. Failure gives a bank of
at least $a+1$ different witnesses against a single selection.
Each comparison forces at least $a-t+1$ disjoint paths, even
after arbitrary projections. The proof uses the avoidance price
$a$ in the very same graph.

## 1. Two families of sets to separate

Use a four-clique-free remainder $B$ at safe cap $c$. Safety
forbids triangles and bare edges (edges without a tip).
Fix independent $I\cup P$ and a disjoint set $Y$, partitioned
into $t$ nonempty independent tests $X_j$. Here $I,P$ are
disjoint and
$$
  a=c-\max\{|T|:T\text{ safe in }B,\ T\cap I=\varnothing\},
        \qquad 1\le t\le a\le k .
$$
Install $k+1-t$ independent sites on $I\cup P$. For the other
$t$ sites start with rows $X_j\cup(I-N_B(X_j))$. There are no
edges between sites. Assume the empty-trace condition of
HeavyAssignments for this one assignment. Explicitly for every
safe $T$ missing $I\cup P$ require
$$
      |T|+k+1-|\{j:X_j\cap T\ne\varnothing\}|\le c.             \tag{1}
$$
When $T$ avoids $I$ but meets $P$, at most $t\le a$ sites fit
alongside it, which is already affordable.

Choose $Z\subseteq I$. Erase all edges from $Z$ to $Y$ and
add $Z$ to **every** test row. Thus $Z$ now sees all sites.
The rows remain independent, all new edges are bare and the
result is four-clique-free.

Call a selection $T$ positive if safe in $B$, meeting $I$, and
$$
        |T|+|\{j:T\cap(X_j\cup(I-N_B(X_j)))=\varnothing\}|>c.
$$
Record $R(T)=T\cap I$. In particular $|T|\ge c-t+1$ and
$|R(T)|\ge a-t+1$.

For a negative record take a set $S$ of $c+1$ old vertices
such that every original forbidden clique in $S$ uses an
$I$ to $Y$ edge. Record the set $D(S)$ of $I$ points on those
cliques. Every such clique contains a unique $I$ point,
and $D(S)$ is nonempty. We have
$$
         |S\cap I|\ge a+1
$$
since removing $I$ leaves an originally safe set.

**Transfer theorem.** The construction has cap at most $c$ if
$$
 Z\cap R(T)\ne\varnothing\ \text{for every positive }T,
 \qquad D(S)\not\subseteq Z\ \text{for every negative }S.       \tag{2}
$$
When all old $I$ to $Y$ edges are bare the criterion is exact.

Indeed any selection using a site misses $Z$ and is originally
safe on the old part. No original forbidden clique away from
$Z$ was destroyed. The new tests there are unchanged. This
gives the first condition by (1). Without a site an excess
contains $c+1$ points whose original conflicts were all
destroyed, giving the second condition. When only bare edges
move, no supports change, so both kinds of violating selection
really survive. When marked edges move, newly bare edges
can block the indicated excesses. We then use (2) only for
sufficiency.

For $k=L(c)-|B|$ a success contradicts maximum order, using
$L(c)=M(c)$ at a cap below the least failure. Thus in that
setting **every** inclusion-minimal transversal $Z$ of the
positive records contains some $D(S)$. Each $x\in D(S)$
has a private positive witness $T_x$ with
$$
                         R(T_x)\cap Z=\{x\}.                     \tag{3}
$$
These are distinct witnesses for one and the same $S$.
This conclusion needs no search for a particular ordering.

## 2. Exact intervals for a complete bare cut

Suppose $I,Y$ are independent and joined completely by bare
edges. Put $W=V(B)-(I\cup Y)$. For each originally safe
$E\subseteq W$ let $U\subseteq I,V\subseteq Y$ be the points
individually addable to $E$ in $B$. Write $m=c-|E|$. Then
$|U|\le m$ and $|V|\le m-a$ since each shore returns together.

Under (1) the complete test for $Z$ is the simultaneous system
$$
       \boxed{\quad |U|-m+t\le |U\cap Z|\le m-|V|
                            \quad\text{for every }E.\quad}       \tag{4}
$$
Indeed selecting any point of $U-Z$ excludes $Y$ and all full
sites. With no $Z$ point one can take all $t$ test sites.
This gives $|U-Z|+t\le m$, automatic when $U-Z$ is empty.
With a $Z$ point all sites are excluded. One can take either
all $U$ or all $U\cap Z$ together with $V$. There are no
other cross constraints, since all the erased edges were bare.
When no $I$ point is selected use (1) and $t\le a$.

In particular uniform fractional density $p$ works whenever
$t\le pa$ and $p|I|\le a$. Integrality is not automatic.
A deterministic special case is $|I|\le 2a-t$. Take any
$\min(a,|I|)$ points. The upper bound holds by $m-|V|\ge a$,
and $|I-Z|\le a-t$ gives the lower bound.

## 3. Simultaneous price of a failed choice

Continue with the complete bare cut. Assume (2) fails for
every choice. In §1 each negative $S$ has $S\cap Y\ne\varnothing$
and $D(S)=S\cap I$. Every positive $T$ misses $Y$. Hence (3)
gives at least $a+1$ witnesses with
$$
                       S\cap T_x\cap I=\{x\}.
$$
Each may be thinned to size $c-t+1$ keeping $x$, since
all $t$ tests are available without transfers. Keep that
choice for the rest of the proof.

**Path theorem.** Fix any such $T=T_x$. In the graph with
all $I$ to $Y$ edges erased both $S,T$ are safe. Take their
symmetric difference with sides $S-T$ and $T-S$. For each
remaining forbidden clique in $S\cup T$, project it to
**any one** pair on opposite sides. Such a pair exists by
safety. In the resulting bipartite graph there are at least
$$
                              a-t+1                              \tag{5}
$$
vertex-disjoint paths from $(S-T)\cap I$ to
$((T-S)\cap I)\cup(S\cap Y)$. The paths can be taken with
all interiors in $W$. They are disjoint within each comparison,
not asserted disjoint across the whole bank.

To prove this, delete a separating set of $b$ vertices, allowing
terminals. Orient each remaining component by keeping or swapping
its two shores between two new selections. Put all exclusive
$I$ points in the first selection and all $Y$ points in the
second. This is consistent precisely because no component joins
the two terminal lists. Include shared points in both selections
except for $x$, put only in the first. Both are safe in the
erased graph, since each projected pair is split or has lost
an endpoint. Both are also safe originally, since the two
contact shores are separated. The second misses $I$. Therefore
$$
            2c+2-t-b-1\le c+(c-a),
$$
giving (5) by vertex Menger. Truncate at the first target
and last source to keep all interiors outside $I\cup Y$.
Each path uses at least one vertex from each of
$(T-S)\cap W$ and $(S-T)\cap W$. Paths to $I$ have odd length
at least three. Paths to $Y$ have even length and cannot
have length two because the original complete cut was bare.

Consequently one may solve (4) by taking **any** minimal
positive transversal whenever the exterior precludes this
bank, for example if $|W|<2(a-t+1)$. More generally one
cheap separator for one private witness of each possible
contained negative record suffices. This route uses the
conditional cap on one of the switched selections.

## 4. In the marked hub comparison

Use the original graph and data of [HeavyAssignments §4](HeavyAssignments.md),
with $B=G-Y_{\rm old}$ and $k=|Y_{\rm old}|+|A|-|Q|$.
For this application move only edges bare in **$G$**, not
merely bare in $B$. Require $I,P,Y$ to avoid the hub labels
and all edges being moved to survive the cut $A$. Test the
families in §1 on old selections avoiding $A$. The ordered
construction can require exterior edges for its own site
triangles. An originally bare edge cannot be one of these,
since every edge in such a row had an original tip.
Thus moving these edges affects no ordered triangle and
no threshold profile. The ordered projection still works
in $B$ with the specified edges erased, since its labels
are not incident to them and no new old support was created.
The cap test suffices at the forbidden order tie. The bank
and (5) apply for a complete cut surviving $A$ with all
edges originally bare. The mixed selections in the path proof
still avoid $A$.

## 5. Repairing both earlier controls

In [HeavyAssignments §§5–6](HeavyAssignments.md) take any $t$
points of $I$ for $Z$ and keep the original test assignment.
This works both for the changed point seeing all of $I$ in
§5 and the arbitrary clique obstruction in §6.
Even erasing **all** edges from $I$ to $Y$ cannot raise the
old cap. The matching and triangle bounds in each gadget
are independent of these edges, and the complete join from
$I$ to its opposite independent shore is untouched. Thus
there are no negative records. A positive set misses at most
$t-1$ points of $I$, since it misses the opposite shore and
the gadgets cannot exceed their individual bounds. So (2)
holds. This restores the full proposed gain on both controls.

For a case where erasing everything fails, take independent
parts $I,W,P,Y$ of sizes $N,N+t-a-r,t,r$, respectively,
with $a\ge t\ge1$, $r>t$ and $N\ge a+r$. Join completely
just the consecutive parts in the path $W,I,Y,P$.
The cap is $N+t$ and avoiding $I$ costs $a$. Partition $Y$
into $t$ nonempty tests and put $k=a+t-1$. Avoiding $I,P$
loses at least one point of $Y$ per missed class, proving
(1). Keeping every edge fails on $I\cup P$ with a test
site. Erasing all fails on $I\cup Y$ even without sites.
Taking $|Z|=t$ works. Indeed a selection meeting $I-Z$ has
at most $N+t$ points even with tests, by (4), and
$|Z|+r\le N+t$. More directly the first alternative uses
either $I,P$ or at most $N-t$ row points, $P$ and $t$ tests.
Every successful common transfer needs at least $t$ points
by taking $I-Z,P$ and all tests. Hence at least $tr$ old
edges must move in this model.

## 6. A surviving family at unbounded path price

There is an exact way to encode a vertex partition problem.
Start with any simple graph $H$ on $I$, $e$ edges, independence
number $l$. Replace each edge by a three-edge path with private
interiors. Add an independent $Y$ of size $l-a$ complete to
$I$, with $1\le t\le\min(a,l-a)$. Take $P$ empty, $k=a$
as a proposed budget and partition $Y$ into $t$ nonempty tests.

This graph is triangle-free. With exactly $J\subseteq I$
selected, the interiors contribute at most $e-e_H(J)$,
attainably. The maximum of $|J|-e_H(J)$ over subsets of
$U$ is $\alpha(H[U])$, by dropping one endpoint per edge.
Thus $c=e+l$, avoiding $I$ costs $a$, and (1) holds since
omitting any test class costs at least one old point.
The transfer works exactly when
$$
          \alpha(H[Z])\le a,\qquad
          \alpha(H[I-Z])\le l-t.                                \tag{6}
$$
Indeed the first pays for using $Y$ with $Z$ and the second
for using all tests with $I-Z$. With neither, the original
interior bound suffices.

For completeness, for every fixed $l\ge3$ there is a finite
$H$ with $\alpha(H)=l$ in which every set of at least half
the order contains an independent $l$-set. Here is a direct
existence proof. On $n$ points take each $l$-set independently
with probability $n^{1+1/4-l}$. With probability tending to
one every subset of size at least $n/3$ contains a chosen set,
by the union bound $2^n\exp(-\Omega_l(n^{5/4}))$. The expected
number of pairs of distinct chosen sets sharing two or more
points is $O_l(n^{1/2})$. The expected number of triples of
distinct chosen sets with three distinct witnesses for their
three pairwise intersections is $O_l(n^{3/4})$, by choosing
the witnesses first and at most $l-2$ further points per set.
By Markov we can achieve both properties with $o(n)$ bad
configurations. Delete one point in the union of each bad
configuration and keep just intact chosen sets.

In the resulting system join two points in $H$ when no
surviving set contains both. Every independent set of size
at least three lies in a single surviving set. Indeed every
triple must lie in one, since three different pair witnesses
would give a forbidden configuration, and the set containing
a fixed pair is unique. Every half of the remaining order
still contains an intact chosen set. This proves the claim.

Now put $l=a+1$, $t=1$. Whichever side of (6) contains at
least half the vertices violates its inequality. The path
price (5) is $a$ and can grow without bound. Here there is
only one old $Y$ point and one test. Even assigning arbitrary
disjoint subsets of $I$ to those two points in place of their
cut contacts cannot help. Fill any unused contacts to one
side, creating only bare edges, to obtain a partition.
This limitation concerns the prescribed operation. These
large sparse controls are below extremal order. For example
if $H$ has $v$ vertices, taking local minima in a random
order gives $l\ge\sum_x(1+\deg_H(x))^{-1}\ge v^2/(v+2e)$.
For fixed $l$ the ratio of the control's order to its cap
therefore tends to two as $n$ grows. A disjoint
union of pentagons already beats its order for large $n$.

[Checks](moving_columns.py) compare the placement and the
two record families, test the two earlier controls, and check
(6) on a small cycle. The unresolved issue is excluding this
kind of obstruction at Ramsey order or finding another opening.
