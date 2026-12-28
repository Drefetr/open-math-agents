# Saving the released cap for a single merge

Let $H$ be triangle-free of order $N$ and independence at most $C$.
The target is $N+d$ at the same cap. For a terminal side $d=k+1$.
The same test applies to any triangle-free comparison part way
through a repair, with its present order and remaining debt.
No residual host-safety property is required.

## 1. Count folds and removals on the same path

Use any sequence of the following moves on the current graph.

* Fold a degree-two vertex off all five-cycles. Lose two vertices
  and one unit of independence.
* Remove the closed neighbourhood of any vertex $v$. Lose
  $1+\deg(v)$ vertices and at least one unit of independence,
  since $v$ can be added to every independent set of the remainder.
  In particular degree two costs three vertices even on a five-cycle.
* More generally remove any $q$ vertices for which the resulting
  independence is at most the current cap minus one. For example this
  holds for a set hitting every independent set of the current cap.
  Count $q$ as the order cost. Cap-preserving edge deletions may be
  interspersed freely, with no charge or new cap unit.

Write $t$ for the number of cap units released and $Q$ for the sum
of the order costs. The remaining graph has order $N-Q$ and cap
$C-t$. Write $M(t)=M_3(t)$ and let $L(t)$ be any constructed
triangle-free order at cap $t$. The matching construction in
[Live §1](../Traces/Live.md) gives

$$
                  M(C)\ \ge\ N-Q+L(t)+\min(t,C-t).             \tag{1}
$$

If a block is below its budget, pad it with disjoint edges to attain
that budget first. A zero budget means the empty graph. One may take
$L(t)=M(t)$ in an existence argument, or use only explicit constructions
below. A gain at least $d$ suffices by restriction. The case $t=C$
with $L(C)=M(C)$ gives no information.

For instance $t$ successive folds can be repaid one edge at a time.
The last folded graph is nonempty when there has been a fold, hence
each edge adds three vertices. This gains $t$ even if $t>C/2$.
Keeping the whole released cap until the end can pay more.

## 2. Cap-independent arithmetic

Define $P(t)=\sum_{j=0}^{t-1}\operatorname{popcount}(j)$. In particular
$P(0)=P(1)=0$. Balanced merging of $t$ edges constructs
$L(t)=2t+P(t)$ at exact cap $t$. Splitting the integers into even and
odd gives the recursion in [Live §1](../Traces/Live.md).

For $f$ folds and $p$ removals of closed neighbourhoods at degree at
most two, $t=f+p$ and $Q\le 2f+3p$. Formula (1) pays at least

$$
            P(t)+\min(t,C-t)-p .
$$

In particular for $2t\le C$ the gain is at least **$f+P(t)$**.
Two folds pay three, one fold and one such removal pay two, and two
such removals pay one, without regard to the presence of pentagons
at the removed vertices. The stronger construction below can replace
$P(t)$ by $L(t)-2t$. The power-of-two identity
$P(2^j)=j2^{j-1}$ for $j\ge1$ follows by counting each binary digit.

A useful improvement at $t=4$ is the circulant on the residues modulo
13 with differences $\pm1,\pm5$. No sum of two allowed differences
is allowed. An independent five-set would have five cyclic gaps at
least two summing to 13. A gap of five is forbidden. The possibilities
left are $4,3,2,2,2$ and $3,3,3,2,2$ up to permutation. In both, a
three must be next to a two, again giving difference five. The set
$\{0,2,4,6\}$ attains four. Thus $L(4)=13$ is available, one better
than the balanced edge formula. This uses no optimal Ramsey number.

## 3. Independent centres, overlap and degree filters

For any independent set $S$ of $t$ vertices put

$$
 E(S)=\sum_{v\in S}(\deg_H(v)-2),\qquad
 \Lambda(S)=\sum_{w\notin S}(|N_H(w)\cap S|-1)_+.
$$

Removing the closed neighbourhoods of the centres successively
is always possible and costs exactly

$$
 |N_H[S]|=3t+E(S)-\Lambda(S).
$$

In particular no distance or simultaneous-fold condition is needed.
For $2t\le C$, failure to pay $d$ by (1) forces, for **every** such set,

$$
          E(S)-\Lambda(S)\ \ge\ L(t)-2t-d+1 .                 \tag{2}
$$

At order $N=M(C)+1-d$ the stronger relative bound is
$|N_H[S]|\ge M(C)-M(C-t)+1-d$, directly from the surviving order.
The explicit inequality (2) needs only lower constructions.
These conditions hold independently on each terminal side and
on every spanning cap-preserving reduction of it in a counterexample.

### Longer walks

Let $U_r=\{v:\deg_H(v)\le r\}$. For $2t\le C$, if
$L(t)-rt\ge d$, then failure forces $\alpha(H[U_r])<t$ and
$|U_r|\le M(t-1)$. Indeed an independent $t$-set in $U_r$ has
$E(S)\le (r-2)t$. For a bound without any unknown Ramsey quantity,
greedy independent selection gives $|U_r|\le(r+1)(t-1)$.
For each fixed $r,d$ one can choose $t=2^j$ with
$(2-r+j/2)2^j\ge d$. These are uniform restrictions for every
$C\ge2t$.

In particular take $r=2$ and any $t$ with $P(t)\ge d$ and
$2t\le C$. In a connected graph which is not itself a cycle the
degree-at-most-two subgraph is a union of paths, including singletons.
A cycle there would already be a whole component. Taking alternate
vertices in each path shows that at most $2(t-1)$ such vertices
can remain if the repair fails. In a general graph use the exact
independence of the paths and cycles, taking the ceiling of half the
order on each path and the floor on each cycle.

### One missing vertex

Suppose now $d=1$.

* For $C\ge2$, degree zero or one repairs immediately.
* For $C\ge4$, two nonadjacent degree-two vertices cost at most
  six. The cap-two block $C_5$ joined with two matching anchors
  adds seven. Thus all remaining degree-two vertices form a clique,
  of size at most two. More generally any vertex at distance two
  from a degree-two vertex must have degree at least four, since
  shared neighbours count in $\Lambda$. After removing the closed
  neighbourhood of any degree-two vertex the remaining graph has
  minimum degree at least three if nonempty, by two successive
  closed-neighbourhood removals.
* For $C\ge6$, an independent triple of degree at most three has
  at most one repeated incidence, by (2) with $L(3)=8$. In
  particular **no vertex has three neighbours of degree at most
  three**, since its neighbours are independent.
* For $C\ge8$, $L(4)=13$ excludes an independent four-set of
  degree at most three. In fact **at most seven** vertices of
  degree at most three remain. Their induced graph has maximum
  degree two by the preceding point. A component of order at least
  six would contain an independent triple in positions 1, 3, 5
  on six consecutive vertices with two repeated incidences.
  The only possible odd cycle is therefore a pentagon. At most
  one pentagon is possible since two give an independent four-set.
  If there is none, the order is at most six by bipartiteness.
  With one pentagon at most two other vertices are possible.

These filters count gains permitted by unrestricted comparison. They
make no claim that a fixed old graph always admits a new star. In
particular a degree-two vertex can lie on a five-cycle and still
be very useful when grouped with other removals.
