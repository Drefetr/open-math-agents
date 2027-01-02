# Pair after seeing the exterior selection

[SwitchCuts](SwitchCuts.md) keeps at most one point of each pair.
We remove this restriction with one bipartite matching per
projection. There is also a test for how many pairs can be fixed
in advance. Failure produces a rectangle of **coexisting** choices,
with actual triangles whose two crossing edges require different
recoveries. An infinite family loses linearly many points under
every fixed pairing on some maximum exterior selection.

## 1. Unrestricted price on two shores

Use one four-clique-free graph $G$ of safe cap $C$. The forbidden
cliques are its triangles and its bare edges (edges in no triangle).
Take disjoint originally safe shores $T,P$ of sizes $m,p$, with
$p\le m$, and a disjoint originally safe set $J$. Fix $J$ in the
answer. On $A=T\cup P$ choose a set $D$ meeting every nonempty
trace $Q-J$ of a forbidden clique $Q\subseteq A\cup J$ that
lies in just one shore after removing $J$. All traces are nonempty.
For every trace avoiding $D$ choose one of its crossing pairs.
Let $E$ be the bipartite graph of those pairs on $A-D$. Put
$$
                 c(J)=\min_{D,E}\{|D|+\nu(E)-p\}.                 \tag{1}
$$
Here $\nu$ denotes maximum matching size. The largest originally
safe set between $J$ and $A\cup J$ has size
$$
                         m+|J|-c(J).
$$
Indeed removing $D$ and a minimum vertex cover of $E$ suffices,
by bipartite matching duality. Conversely from any valid answer
take all omitted shore points as $D$. One may restrict $D$ to
inclusion-minimal covers of the one-shore traces. Shrink the
omissions to such a cover, then project each remaining trace
through an omitted point. The other omissions still cover $E$.
A single choice gives a constructive bound. Optimizing the
choices need not be efficient.

The price can be **negative**. Allowing a fresh injection of $P$
into $T$ for each answer and keeping the one-per-pair restriction
replaces $c(J)$ by $\max(0,c(J))$. Indeed trim the retained shore
points to at most $m$. Match retained points of $P$ into unused
points of $T$ and complete arbitrarily. If withdrawals are allowed
as well, the unrestricted gain over $m$ is exactly
$$
                      \max_{I\subseteq J} (|I|-c(I)).
$$
Unlike a fixed switch assignment, (1) can use both members of
a previously designated pair, and it accounts for any number of
terminal contacts on either shore.

**Funding.** At a least failure take $n>M(C)$, where $M(j)$ is
maximum triangle-free order with independence number at most $j$
and $M(0)=0$. Open $P$ and optionally delete $Y$ disjoint from it,
$B=p+|Y|>0$, $H=G-(P\cup Y)$. Take $T$ an intrinsic maximum
of $H$, still with $m\ge p$. Put $d=C-m$ and let $h\le C$ be
least with $M(h)\ge B$. Then $d<h$ by smaller-cap comparison on
$H$ and disjoint union. For any $U\subseteq V(H)-T$ every
intrinsically safe $J$ of $G[U]$ is originally safe. If every
such $J$ has $c(J)\le k$ and $0\le h+k-1<C$, then
$$
                         |U|\le M(h+k-1).                       \tag{2}
$$
Indeed $|J|\le d+c(J)$. Any one selection with $|J|-c(J)\ge h$
already forces the paid reduction, regardless of other selections.
There is no need to obtain all these returns on one pairing.

## 2. The cost of insisting on a common pairing

Fix any nonempty family of actual recoveries $R$, each safe in
$G$, with $|R\cap A|\le m$. They can have different exterior
parts. Join $x\in P$ to $y\in T$ in $K$ precisely when no
recovery contains both. Write $\delta=p-\nu(K)$. Then
$$
 \delta=\max_{\substack{X\subseteq P,\ Z\subseteq T\\
          \text{each }(x,z)\in X\times Z\text{ occurs together}}}
                      (|X|+|Z|-m).                             \tag{3}
$$
This is Hall deficiency with $Z=T-N_K(X)$. Complete a maximum
matching in $K$ to any injection. Every recovery loses at most
$\delta$ points on this one pairing by dropping one point from
each doubly occupied pair. This is an upper bound on simultaneous
loss. The bad pairs need not all fail on the same selection.

For any maximizing rectangle the following hold.

* No crossing edge inside it is originally bare.
* Every original triangle in $X\cup Z$ has both crossing edges
  realized in recoveries. Those two recoveries necessarily differ:
  each omits the opposite vertex of the triangle.
* Every projection of these triangles to one crossing edge each
  has matching number at least $\delta-d$. Indeed deleting a
  minimum vertex cover leaves an originally safe set, since both
  shores are safe and there are no crossing bare edges. The same
  argument gives transversal number at least $\delta-d$ for the
  triangles themselves. Thus a maximal disjoint packing contains
  at least $\lceil(\delta-d)/3\rceil$ actual triangles.

In particular if the largest disjoint packing of mixed triangles
whose two crossing edges both occur in the family has size $a$,
one pairing loses at most $d+3a$ simultaneously. At first-failure
order $d<h$. When responses are nonunique one may minimize (3)
over the choice of **one whole recovery per request**. Failure of
every common pairing with loss at most $b$ forces the rectangle
and its triangle witnesses for every such choice, with
$\delta\ge b+1$. No assertion that the rectangle is independent
of the choices is needed.

### Two common witnesses for many triangles

Give the recoveries any probability distribution. Let $q_{xz}$
be the probability of retaining both points, and let $L$ be the
minimum expected number of doubly occupied pairs over injections.
For $0<\theta<1$ use $q_{xz}\le\theta$ as the allowed edges
in (3). The new deficiency $b$ satisfies $L\le p\theta+b$ by
completing a maximum matching. The resulting rectangle has every
crossing probability greater than $\theta$. The same argument
packs at least $(L-p\theta-d)/3$ disjoint triangles there.
For each, two independent draws realize opposite crossing edges
with probability at least $2\theta^2$, since the two events in
one draw are disjoint. Thus when $L>d$, taking
$\theta=2(L-d)/(3p)$ gives **one pair of actual recoveries**
realizing opposite choices on at least
$$
                        \frac{8(L-d)^3}{81p^2}                 \tag{4}
$$
vertex-disjoint triangles. The packing is fixed before drawing.
This conclusion needs an expected collision lower bound. High
worst-case loss of a fixed pairing alone does not supply the
distribution in this argument.

## 3. Linear separation even under arbitrary cross-copy pairings

Here is a control where the issue persists for actual intrinsic
maxima. Use $r$ disjoint copies of the following construction.
In one copy take four groups, two of type T and two of type P.
For each of the four triples of groups form a triangle on three
fresh vertices, one occurrence in each of its groups. A group
thus has three occurrences. Give it two independent guards, each
joined to all three occurrences of that group. Put occurrences on
the shore of their type and guards on the other shore.

Give each group a terminal adjacent to its three occurrences.
Join the two terminals of each type by an edge. Thus the exterior
test set $U$ of all terminals induces $2r$ disjoint edges. To
make the base intrinsic after opening, add these supports.

* For each of the two triangles with two T occurrences, give
  their edge an extra tip and give the tip two private leaves
  in $T$. The tip is outside $T,P,U$.
* For each terminal $z$ add a private $f_z\in T$ and a gate
  $g_z\in P$, forming the triangle $zf_zg_z$. Give the gate two
  private leaves in $T$.

There are no other edges. The only triangles are those specified:
an occurrence has just one original triangle, the other occurrences
of its group are independent, and the two same-type terminals see
disjoint groups. Extra tips and gates have independent leaves.
In particular there is no four-clique. The guards' contacts,
terminal-occurrence contacts, terminal pairs and leaf edges are
bare. Both shores are originally safe.

Per copy $m=26$ and $p=14$ before padding. In $H=G-P$ the
T-occurrence edges retain their extra tips and each $zf_z$ is
bare. Thus $T$ is intrinsically safe and maximum: relative to $T$
any terminal costs its private point and any extra tip costs its
two leaves. One may add unused gates in $P$ with two private
leaves in $T$.

In the full graph a maximum excludes gates and extra tips in
favour of leaves. Each group contributes at most two unless all
three occurrences are present, since taking even one occurrence
excludes both guards. At most two groups can be full by the
original triangles. Thus the four groups contribute at most ten,
exactly their contribution to $T$. Terminals contribute at most
two. For either choice of one terminal per type, take the guards
of its two requested groups and all occurrences of the other two,
keeping all leaves and private points. This attains the bound.
Consequently $C=m+2r$ with $m$ now the total base size. Every
maximum $J$ of $G[U]$ has $c(J)=0$, and on $T\cup P\cup J$
the optimum is unique. In fact both requested groups must omit
all occurrences, forcing the other two full. Gates cannot be
present at equality. This also shows why partial use of a group
cannot rescue a failed pairing.

Fix **any** injection of $P$ into $T$, even across copies.
Of the $6r$ P occurrences at most $4r$ can be paired to guards
of their own group. Choose the requested group independently
and uniformly per type per copy. Each of the remaining at least
$2r$ occurrences is simultaneously retained with its mate with
probability at least $1/4$. Indeed a T occurrence has an
independent type choice, a guard of another P group is either
positively correlated or independent, and leaves and private
points are always taken. Some request therefore has at least
$r/2$ doubly occupied pairs in its unique optimum.

Any restricted response to this request must change at least
one endpoint of each such pair. At least $r/80$ original copies
or padding units must change, since a copy has only 40 shore
points and a padding unit only three points.
Every changed unit loses at least one point by uniqueness and
additivity, even allowing withdrawal of terminals. Thus some
maximum request costs at least $r/80$ on every fixed pairing.
Before padding, the same distribution has $L\ge r/2$.
For (4) one can use the sharper local deficit zero, since the
original safe rank on $A$ is exactly $m$ by the group bound.
Padding to $p=M(2r)$ is possible for large $r$ by
[Ramsey growth](RankLoss.md). The adaptive drop pays this bill
exactly, while the fixed pairing cannot certify the same drop
**uniformly on all maximum requests**.

This separation concerns uniform response. One favorable request
already suffices in (2), and choosing its pairing afterwards
always works here. The controls have leaves and are below
first-failure order. It remains open to force even one funded
response in a first failure.

[Checks](adaptive_pairings.py) exercise the projection formula,
the coexistence rectangle and the control.
