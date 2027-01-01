# Ramsey recovery from fractional answers to incompatible tests

One site may use parts of several tests' combined weight. Different
sites may discard different conflicting tests, with no rounding to
one returned point per test. A weighted forest estimate keeps a
constant fraction of Ramsey order when the conflict cost is small.

## 1. Order theorem

Let $H$ be four-clique-free of safe cap $C$, with slack
$k=L(C)-|H|$ to maximum order. Safe sets avoid triangles and bare
edges. Take pairwise disjoint safe rows $R_i$ in $H$. Say $S$
answers $i$ if it misses the isolates of $H[R_i]$ and contains
no whole edge of that row. For independent tests this means
$S\cap R_i=\varnothing$. Suppose
$$
 0\le w_i\le1,\qquad
 \sum_{i\text{ answered by }S} w_i\le C-|S|
                       \quad(S\text{ safe in }H).                  \tag{1}
$$
Choose any graph $F$ on the indices such that the union of rows
in each independent set of $F$ is safe and preserves all their
isolates. For example project each crossing bare edge or triangle
inside the union onto any two different involved rows, and also
join the rows of every crossing edge incident to a row isolate.
Let
$$
          W=\sum_i w_i,\qquad E=\sum_{ij\in F}\max(w_i,w_j).
$$
Zero-weight indices can first be discarded. For sufficiently large
$W$ put
$$
 s=\lfloor W/20\rfloor,\quad b=\lfloor s/4\rfloor,\quad
 N=M(b)-b,\quad q=\lceil 2b^2/N\rceil.
$$
Here $M(j)$ is maximum triangle-free order at independence at most
$j$. Then
$$
      \boxed{\quad E\le s^2/(2048q)\ \Longrightarrow\
                    k\ge N/4 .\quad}                              \tag{2}
$$
The conclusion comes from installing at least $N/4$ sites.
In particular [Ramsey growth](RankLoss.md) gives
$k+E=\Omega(W^2/\log W)$.

**Paying for shared points first.** For any common deletion $Y$
restrict the rows to surviving points. Take $F_Y$ by the same
union rule, using safety **frozen in $H$** and preserving the
surviving original row isolates. Newly isolated points need not
be preserved. The answer weights stay fixed. With
$E_Y=\sum_{ij\in F_Y}\max(w_i,w_j)$ the bound is
$$
       k+\min_{Y,F_Y} (|Y|+E_Y)=\Omega(W^2/\log W).
$$
Indeed the proof of (2) works with slack $k+|Y|$ and cost $E_Y$.
Even if new sites restore a lost tip on an old edge, no originally
bare edge gains one. Thus the old part is safe in $H$, and it
answers the original requested rows since it contains no deleted
point. In particular, for every maximal matching of crossing edges
between rows with size $m$, deleting its endpoints leaves the
empty conflict graph, giving $k+2m\ge N/4$. The weighted form
allows an entire residual list of lightly priced pairs to remain.

For [PooledShores](PooledShores.md) take $H$ to be the intrinsic
exterior after the opening and common deletion. For disjoint
independent tests it suffices that the **total weight missed**
in each group is at most its available return count in that
selection, or just that the total across all groups is at most
their combined count. Equation (1) even permits direct deficit
credit. In this application count conflicts within a group as
well as across groups. If the site count exceeds the opening
and deletion cost plus the original slack, the output beats
maximum order.

## 2. A weighted forest argument

We first find $s$ disjoint bins of indices, each independent in
$F$ and of mass at least two. Assign each index independently to
one of $n=\lfloor W/8\rfloor$ bins uniformly. A bin's mass has
mean $\mu=W/n\ge8$ and variance at most $\mu$, so its probability
of mass below three is at most $\mu/(\mu-3)^2\le8/25$. Delete
one end of each internal conflict. The expected total mass lost
is at most $E/n$. Thus the expected number of bins losing more
than one is at most $E/n\le n/2048$ under (2)'s hypothesis.
Some outcome leaves at least $s$ good bins.

Between the retained bins $u,v$ give the pair cost
$$
 c_{uv}=\min\left(1,\sum_{i\in u,\ j\in v,\ ij\in F}
                                      \max(w_i,w_j)\right).
$$
The sum over unordered pairs is at most $E$. Whenever a bin has
total cost below one to some other bins, it can discard **all**
its indices seeing those bins and retain mass at least one.
No truncation on the incident costs was active in this case.

Take a triangle-free extremizer at $b$. Set aside a maximum
independent set of $b$ abstract labels (otherwise add an isolate).
Each other site requests its neighbouring labels, a nonempty set.
Adjacent sites have disjoint requests. The total request length
is at most $b^2$ by neighbourhood independence, so at least $N/2$
sites request at most $q$ labels. Every independent site selection
requests at least its size in labels by adjoining unseen labels.

Keep bins of weighted degree at most $\Delta=4E/s$, at least
half by the degree sum. Inject two distinct options per abstract
label uniformly into these bins, using a single injection across
sites. For a particular short request, repeatedly choose an
option with total cost below one to the options of the **other**
remaining labels, and remove its label with both options.
If this finishes, each chosen bin can discard its indices conflicting
with any later bin as above. The retained indices are jointly
independent and each chosen bin contributes at least one.

If stuck on $r$ labels, $2\le r\le q$, every one of their $2r$
positions has incident cost at least one to positions of other
labels. For any specified $r$ labels, condition on an injection
with this property. Have each position independently point to a
neighbour with probability proportional to the cost. The resulting
undirected graph has no isolated vertex, hence contains a forest
of $r$ edges. A specified forest is present with probability at
most $2^r$ times the product of its edge costs. Indeed choose a
direction witnessing each edge. Repeated tails are impossible,
and for distinct tails independence and the degree lower bound
give the product bound. Thus the sum of these bounds over forests
is at least one whenever stuck, and is nonnegative otherwise.

Average over injections. For each specified forest the expected
product is at most $(4\Delta/s)^r$, by exposing roots and then
children, with at least $s/4$ choices at each exposure since
$2q\le s/4$ for large $s$. Each conditional expected cost is
at most $4\Delta/s$. As a result the probability of getting stuck
on any sublist of the request is bounded by
$$
 \sum_{r=2}^q {q\choose r}{2r^2\choose r}(8\Delta/s)^r
 \le\sum_{r=2}^q(16e^2q\Delta/s)^r<1/2 ,
$$
since $\Delta\le s/(512q)$. Here $e$ is Euler's number.
This extends [TwoOptions](TwoOptions.md) to cumulative loads,
including failures in which every individual conflict is tiny.

Fix an injection leaving at least $N/4$ successful sites. Install
their induced graph, joining each to the union of the rows at
its retained indices. Row safety and disjointness at adjacent
sites preserve four-clique-freeness, old bare edges and bareness
of site edges. Each used row isolate stays isolated in the union
and gains no other site as a supporting tip on its site contact.
Thus the old part $S$ of a safe selection answers every retained
index of each selected site. For each distinct requested label
take the contribution from any one selected user. Different labels
have disjoint bins, so the weight answered is at least the number
of labels and hence of selected sites. Now (1) proves (2).

## 3. One family of near-maxima

Suppose every row can be answered individually at deficit at most
one. Let $d$ be the maximum ordinary degree of $F$. There are
nonnegative weights $\lambda_S$ on safe selections with
$$
 \sum_{S\text{ answering }i}\lambda_S\ge1\quad\text{for every }i,
 \qquad \sum_S\lambda_S(C-|S|)
 = O\left(1+\sqrt{k\log(k+2)}+d\log(d+2)\right).                  \tag{3}
$$
By finite linear programming duality as in [ShallowCover](ShallowCover.md),
the minimum cost is maximum $W$ in (1). The upper bound of one
on each weight follows from individual answerability. Since
$E\le dW$, (2) gives $W^2/\log W=O(k+dW)$ for large $W$.
Taking the larger term and inverting yields (3). More generally,
without individual answerability, allow payment of one unit to
cover any row directly. The corresponding extra dual constraints
are exactly $w_i\le1$, so the same total price holds including
these direct payments.

In fact (3) holds with the right side minimized over all $Y,F_Y$,
using $k+|Y|$ and the maximum degree of $F_Y$. Apply the preceding
deletion bound to the same dual solution for the original rows.
Thus the resulting cover still answers the original rows in $H$.

In particular if $k=O(C)$ and $d=O(\sqrt C)$ the price is
$O(\sqrt C\log C)$, uniformly in the number of disjoint rows.
Greedy colouring followed by ShallowCover alone gives only
$O(C^{3/4}\sqrt{\log C})$ at those upper scales. The disjointness
hypothesis matters here.

## 4. A triangle-free control with a fractional gap

Let $m=ab$ with integers $a,b\ge2$. Use independent vertices
$x_1,\ldots,x_m$. For each $b$-set $B$ of indices make a bank
of $b-1$ independent points, all seeing exactly the $x_i$ with
$i\in B$ among these $m$ vertices. Between every two points of
different banks put a three-edge path with fresh internal vertices
and no direct edge. Write $P$ for the number of paths. This graph
is triangle-free.

Fix the omitted indices $X$ on the $x$ vertices. The maximum
independent size with precisely these omissions is
$$
                 m-|X|+P+(b-1)[|X|\ge b].                          \tag{4}
$$
Each path pays one internal point unless both ends are selected,
when it pays zero. If bank selections occupy two or more banks,
removing one selected point from a smallest occupied bank recovers
at least one internal point and costs just one. Iterate down to one
bank. A bank can be used exactly when its index set lies in $X$.
This proves (4), with cap $m+P$.

To realize any prescribed conflict graph $F$ on the tests, add
a separate isolated edge per pair in $F$, giving one end to each
incident test. Row $i$ consists of $x_i$ and its assigned ends.
The cap rises by $|E(F)|$ and the host stays triangle-free.
If a selection misses rows $J$, (4) gives deficit at least
$|J|/b$, even ignoring any matching loss. Thus $w_i=1/b$ works
with total $a$. Each individual price is one. For any $b$-set
independent in $F$ one can miss all its rows at cost one by
taking the corresponding bank and orienting every added edge
away from these rows.

For example let $F$ be a disjoint union of cliques of size
$D=\lfloor c a/\log a\rfloor$ with a possibly shorter last
clique, for sufficiently small fixed $c>0$ and large $a$.
There are at least $b$ cliques. Any two indices in different
cliques extend to an independent $b$-set. Consequently any
integral solution of (1) is supported on a single clique and
has mass at most $D=o(a)$. Meanwhile $E\le aD/2$ meets (2)
for small enough $c$, yielding $\Omega(a^2/\log a)$ sites.
Counting every conflict at unit cost instead gives an edge count
of order $abD$, arbitrarily larger as $b$ grows.

This construction only separates the weight and conflict tests
on the specified rows. It is far below Ramsey order. The theorem
does not yet produce a large feasible mass in a first failure.
[Checks](weighted_answers.py) accompany the paper proof.
