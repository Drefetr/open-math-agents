# Resetting shared bare contacts before Ramsey recovery

The sharpness hosts of [OverlapPayment](OverlapPayment.md) admit
a full contact reset. So do variants in which removing **any one**
request contact breaks the prescribed deficit. In general one can
optimize the number of separated requests without requiring the
other requests to separate. We give an exact simultaneous test and
a family with an unbounded gap between simultaneous and individual
tests.

## 1. An exact partial reset

Let $H$ be four-clique-free of safe cap $C$. Safe sets avoid
triangles and edges without tips. Let $P,X$ be disjoint independent
sets with $p=|P|$. Write $W=V(H)-(P\cup X)$. No vertex of $W$
may see both a member of $P$ and a member of $X$. Suppose every
safe set meeting $P$ has size at most $C-a$, where $a\ge1$.

Change the bipartite graph between $P$ and $X$ arbitrarily.
Every possible such edge is bare. No triangle changes, and all
other bare statuses remain unchanged. For $T\subseteq W$ safe
in $H$ let $I_T\subseteq P$ and $X_T\subseteq X$ be the points
individually addable to $T$. These lists are invariant under the
reset. All points on either list are simultaneously addable on
their own side. Put
$$
                 d_T=C-a-|T|-|X_T|.
$$

Choose $B\subseteq P$ to separate. Require their new contacts
$Y_i\subseteq X$ to be pairwise disjoint. If separation of full
neighbourhoods is desired, also check that their fixed neighbourhoods
in $W$ are pairwise disjoint. For the existence test one may give
every label outside $B$ **all** of $X$. This only adds bare edges.
Then the cap and prescribed deficit hold exactly when, for every $T$,
$$
 \begin{array}{ll}
 d_T\ge0:&
 |\{i\in B\cap I_T:Y_i\cap X_T=\varnothing\}|\le d_T,\\
 d_T<0:& |Y_i\cap X_T|\ge 1-d_T\quad(i\in B\cap I_T).
 \end{array}                                                     \tag{1}
$$
The same assignment is required for all tests.

Indeed a selection avoiding $P$ is unchanged. A selection using
a label outside $B$ takes no point of $X$ and was already safe.
For nonempty $U\subseteq B\cap I_T$ the largest size with exactly
those labels and exterior $T$ is
$$
              |T|+|X_T|+\sum_{i\in U}(1-|Y_i\cap X_T|).
$$
When $d_T\ge0$ only positive terms can create an excess. When
$d_T<0$ each singleton must pay the full negative bound, which
also suffices for any nonempty sum. This proves (1).

For a single test with $b_T=|B\cap I_T|$ the exact supply needed
is $(b_T-d_T)_+$ if $d_T\ge0$, and $b_T(1-d_T)$ otherwise.
These individual bounds need not suffice together.

### Allowing arbitrary shared triangle tips

In fact the full separation test needs **no anticompleteness
assumption on the exterior**. Choose just the labels to be reset
as $P$, putting any others into $W$ with their contacts fixed.
Require the deficit only through this chosen pool. Let $P,X$
be independent, now allowing arbitrary common neighbours in $W$.
Test any proposed disjoint $Y_i$ as follows.

A four-clique would need an edge $ix$ with $x\in Y_i$ and an
edge inside $N_W(i)\cap N_W(x)$, so reject exactly these additions.
Safety on $W$ itself never changes. For each safe $T$ recompute
$I_T,X_T$ after installation. Equivalently, for $u\in P\cup X$
reject $u$ if two adjacent points of $T$ see it, or some contact
to $T$ is bare **after** the reset. These lists account for
restored and lost support even on contacts to unselected points.
In addition to (1) with $B=P$, require
$$
                          |T|+|X_T|\le C .
$$
In (1) replace $Y_i\cap X_T$ by
$$
 \{x\in Y_i\cap X_T: ix\text{ is now bare or }
                           T\cap N_W(i)\cap N_W(x)\ne\varnothing\}.
$$
These tests are necessary and sufficient. With $T$ fixed the
remaining conflicts between individually available points are
exactly the displayed pairs. They form disjoint stars since the
rows are disjoint on $X$. The proof of (1) applies verbatim,
and the separate cap test handles the empty label set. In
particular (2) below still follows for separated full rows.
Saturating unchosen labels without recomputation was specific
to bare contacts.

## 2. The order consequence and a simultaneous construction

Suppose $H$ is left after $q$ deletions at maximum order. If (1)
holds and the separated full rows number $b=|B|\ge a+1$, then
[StarPayment](StarPayment.md) applied **after** the reset gives
$$
                         q\ge M(a)+b-2,                          \tag{2}
$$
where $M(a)$ is triangle-free Ramsey order at independence at most
$a$. The right side increases by two under the bounded colour class
hypothesis there. No minimum-mark or hub tie rule is required.

A direct sufficient condition uses one ordering of $X$ in which
each $X_T$ is an interval, allowing also cyclic intervals. Give
consecutive points cyclically to the $b>0$ labels. For cyclic
intervals require $b$ to divide $|X|$. This works if
$$
 \begin{array}{ll}
 d_T\ge0:& |X_T|\ge b-d_T,\\
 d_T<0:& |X_T|\ge b(1-d_T)
 \end{array}
$$
whenever $B\cap I_T$ is nonempty. Indeed the interval meets at
least $\min(b,|X_T|)$ labels and every label gets at least
$\lfloor |X_T|/b\rfloor$ points. When $I_T=P$ these are also
necessary. In that case the first bound is automatic since
$T\cup P$ is safe. A laminar family of lists admits a linear
interval order by ordering the children of its inclusion forest,
adding singleton leaves and the whole bank as necessary.

## 3. Reset even when every contact is essential

In the realization of OverlapPayment take $X$ to be the union
of the larger shores and keep the private leaves in $W$. In
each larger shore keep just the designated private point at
each label. The leaves and block argument there gives the same
cap and deficit, with all rows now disjoint. The number of shared
incidences initially can be arbitrarily large.

For a stronger control give each of $p$ independent labels one
private leaf. Add $a$ disjoint copies of $K_{p,p-1}$. In each
larger shore give each label exactly one neighbour by an arbitrary
map, including a constant map. This is a bipartite graph with
cap $C=p+ap$. All leaves and larger shores attain it. Using any
label costs at least one point in every block, and taking the
smaller shores attains the deficit $a$ with any prescribed nonempty
label set and its complementary leaves.

Removing any one contact to a block lets its label attain size
$C-a+1$ by taking that entire larger shore and the other smaller
shores. Removing a leaf contact also gains one through its label.
Yet replacing each map by a bijection preserves the deficit and
separates all labels. Thus the entire $M(a)+p-2$ recovery applies
for $p\ge a+1$ even from a complete overlap graph with every
incidence essential. No deletion of a shared point is needed.

## 4. A matching barrier to the simultaneous assignment

Let $F$ be any triangle-free graph on $n$ points, $p=n-\alpha(F)>0$.
Give each point $v$ a leaf $x_v$. Add $a$ disjoint copies of
$K_{p,p-1}$, with the convention that the smaller shore is empty
when $p=1$. Take $X$ to consist of the leaves and larger shores.
Add $p$ independent labels $P$ each seeing **all** of $X$.
Then $W$ consists of $F$ and the smaller shores. The graph is
triangle-free. Its cap is $C=n+ap$ by the leaf pairs and the
larger shores. With any label present the maximum is
$p+\alpha(F)+a(p-1)=C-a$.

Here the largest separated subset preserving this deficit by a
reset of $P$ to $X$ has size exactly
$$
                              \nu(F).                            \tag{3}
$$
For the upper bound take $T$ to consist of all smaller shores
and any independent set $S$ of $F$. When $p\ge2$ this gives
$d_T=0$ and $X_T$ consists of the leaves outside $S$.
Each separated label must own leaves whose indices contain an
edge, or one could take their indices as $S$. These edges are
disjoint. For $p=1$ the upper bound is immediate from $\nu(F)=1$.

Conversely assign the two leaves of a matching edge to each
separated label, and one distinct point per label in each larger
shore. Saturate the other labels. If $k$ smaller shores are
untouched by $T$, then $d_T\ge-k$. Each assigned row meets
$X_T$ at least $1+k$ times since the selected part of $F$ misses
one end of its edge. This proves (1). All the individual supply
tests even for $B=P$ hold, since $|X_T|\ge p+kp$.

For disjoint pentagons the individual tests therefore allow three
labels per component while a common reset separates only two.
The gap grows linearly. The same matching subpool still supports
(2) when large enough. This is an exact barrier for the specified
contact domain, not for general recovery. Both controls are below
first-failure order. It remains open to force an affordable reset
or another reduction in the actual extremizer, in particular when
every candidate reset changes the available exterior lists.

[Physical checks](bank_reset.py).
