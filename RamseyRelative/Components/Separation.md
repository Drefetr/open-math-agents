# Adding bare edges to separate large independent sets

This lemma is used in [Obstruction](Obstruction.md). Let $h$ tend to
infinity through integers. Put $n=h^{20}$ and $\eta=1/1000$.
Start with a prescribed graph $G_0$ and a distinguished set $P_*$
partitioned into classes. Edges to be added have both ends in $P_*$
and run between different classes. There is a specified list of
eligible pairs. Every eligible pair is a nonedge without a common
neighbour **anywhere** in $G_0$.

## 1. Hypotheses and conclusions

Use these size conditions, with constants independent of $h$.

* $|P_*|=O(h^{22})$. There are $O(h^2)$ classes. In each class $i$
  there is a specified subset $D_i$ of size at most $2n$.
* The prescribed graph on $P_*$ has $O(h^{22}\log h)$ edges and
  maximum degree $O(h^{18})$. This degree bound concerns the induced
  graph only.
* For any two sets $A,B$ of $\lceil\eta n\rceil$ points each,
  using disjoint collections of classes, there are at least
  $|A||B|/2$ eligible pairs between them.
* Each class $i$ has a list $E_i$ of vertices of $P_*$
  outside that class. Every $x\in E_i$ has at least $n/3$ eligible
  partners in $D_i$.

For all sufficiently large $h$ there is a selection $G_+$ of
eligible edges with the following properties.

1. Every added edge is bare in $G_0\cup G_+$. Every triangle of
   this union was already present in $G_0$.
2. The maximum degree of $G_+$ is $O(h^3)$.
3. Every pair $A,B$ as above has an added edge between its sets.
4. For any $S\subseteq E_i$ with $1\le |S|\le3\eta n$,
   at least $10|S|$ distinct points of $D_i$ have an added
   neighbour in $S$. For singletons we can also require at
   least $h/10$ such neighbours.

Consequently any set of at least $4\lceil\eta n\rceil$ points of
$P_*$ containing no added edge has all but fewer than
$\lceil\eta n\rceil$ points in one class. Indeed if a class has
at least this many points, use property 3 against its complement.
Otherwise accumulate classes until reaching the threshold. This
uses fewer than twice the threshold and leaves enough points
for the other set, a contradiction.

## 2. Sampling before triangle deletion

Select eligible edges independently with probability $p=h^{-19}$,
calling this graph $R$. A sum $X$ of independent Bernoulli variables
of mean $\mu$ is below $\mu/2$ with probability at most
$\exp(-\mu/8)$, by applying Markov's inequality to $2^{-X}$ and
using $1-u\le e^{-u}$. The probability of at least $a$ hits is
at most $(e\mu/a)^a$ for integral $a\ge1$, by counting $a$-subsets
and $a!\ge(a/e)^a$.

With probability tending to one the maximum degree is $O(h^3)$
and every vertex sends at most $10h$ edges to each $D_i$. Indeed
the means are $O(h^3)$ and at most $2h$ respectively, and there
are only polynomially many tests.

For property 3 each pair has expected edge count at least
$\eta^2nh/2$. With probability tending to one, all counts are at
least half their means. There are only $\exp(O(n\log h))$
pairs of sets to test, since each set has $O(n)$ members.

For property 4 let $|S|=k$, and temporarily exclude **any** set
of at most $10k$ points of $D_i$. There are still at least
$k(n/3-10k)\ge kn/4$ eligible pairs, hence expected edge count
at least $kh/4$. All these tests simultaneously give at least
$kh/8$ edges with probability tending to one. For each $k$ the
number of tests is $\exp(O(k\log h))$ and the tail is at most
$\exp(-kh/32)$, summable over $k$ with sum tending to zero.

## 3. Cost of making every new edge bare

Delete all sampled edges belonging to any triangle of $G_0\cup R$.
No triangle has just one sampled edge, by eligibility. Every
triangle at issue therefore lies in $P_*$. We show that with
probability tending to one, at **every** vertex $v$ the number
of deleted incident edges into **each** $D_i$ is $o(h)$.
Condition only on the sampled star at the particular $v$ under
discussion when using conditional independence. The degree bounds
of §2 for that star fail with probability negligible even after
a union bound over $v$.

* **Three sampled edges.** Inside the sampled neighbourhood of
  $v$ the conditional expected number of sampled edges is
  $O(h^6p)=O(h^{-13})$. With probability tending to one there
  are at most three for each $v$, by the upper tail and a union
  bound over $O(h^{22})$ vertices. Each costs at most two star
  edges.
* **A prescribed edge opposite $v$.** Write $D=G_0[P_*]$.
  With probability tending to one no sampled neighbourhood
  contains two vertex-disjoint edges of $D$. A union bound costs
  $O(h^{22}(h^{22}\log h)^2p^4)=o(1)$. Also for every ordered
  pair $v,u$, at most 60 sampled neighbours of $v$ are adjacent
  to $u$ in $D$. The mean is $O(h^{18}p)=O(h^{-1})$, and the
  tail bound beats $O(h^{44})$ choices. If the induced prescribed
  graph on the sampled neighbourhood has an edge, its two ends
  cover all such edges. At most 122 sampled star edges are lost
  in this case.
* **A prescribed edge incident to $v$.** For a sampled neighbour
  $x\in D_i$, its edge to $v$ can be lost this way only if
  there is a sampled edge from $x$ to a prescribed neighbour
  of $v$ in $D$. The two endpoint sets are disjoint. Conditional
  on the star, the number of such cross edges has mean at most
  $10h\cdot O(h^{18})p=O(1)$. There are fewer than
  $\lceil\sqrt h\rceil$ such edges simultaneously at all $v,i$
  with probability tending to one, by the same upper tail.

This proves the claimed loss into each $D_i$. Thus §2's small-set
tests still leave at least $kh/10$ edges beyond any $10k$ excluded
points for sufficiently large $h$, giving property 4. For the
large-set tests the two sets may include vertices outside every
$D_i$, so a separate estimate is needed. The expected **total**
number of triangles with three sampled edges or with two sampled
edges and a prescribed one is at most
$$
 O(h^{66}p^3+h^{22}\log h\cdot h^{22}p^2)
     =O(h^9+h^6\log h).
$$
By Markov's inequality the total deletion cost is $o(nh)$ with
probability tending to one, for instance at most $3h^{12}$.
Thus property 3 also survives. All the required events hold
simultaneously with positive probability. Fix one outcome.
