# Ramsey order forces many forests on every maximum safe set

Let $C$ be the least failing cap and $G$ any four-clique-free
graph of safe rank $C$ and order $n=M(C)+e$, $e>0$. Here safety
excludes bare edges and triangles, and $M(a)$ is maximum
triangle-free order at independence number at most $a$.
No extremal tie-break or independence preprint is needed.

Fix **any** maximum safe set $T$. It need not be independent.
For each triangle with one point in $T$, arbitrarily choose
just one of its two exterior points to record that point of $T$.
The following conclusions hold for every simultaneous choice.

* For each integer $b\ge1$, there is a partition of $T$ into
  $O(b\log(2+b))$ parts, with **$b$ spanning trees on each part**
  realized by paths of length two. All interiors are distinct
  across all trees and parts. Each interior records both ends
  and records nothing outside its part.
* All but $O(b^2\log(2+b))$ labels belong to one part. Thus for
  $b=o(\sqrt{C/\log C})$ a single set of $C-o(C)$ labels
  carries all $b$ trees. For each fixed $\epsilon>0$ one may take
  $b=\lfloor c_\epsilon C/\log C\rfloor$ and still cover
  $(1-\epsilon)C$ labels by a bounded number of parts of
  linear size. Even after excluding a sufficiently small constant
  fraction of all outsiders as interiors, the latter conclusion
  holds. With adaptive assignment we can also reserve whole
  exterior witnesses disjointly (§5). These trees together use $\Omega_\epsilon(n)$ outsiders.
* There is a finite alternative. A partition violating the
  Ramsey price below exhibits an actual smaller-cap counterexample
  in one private region. At the other extreme, a partition
  maximizing the forest shortage must support the tree systems
  **inside** its private regions.

This combines the private-rank argument of
[PrivateRestoration](PrivateRestoration.md) and the simultaneous
layers of [LayeredRoutes](LayeredRoutes.md). Here Ramsey order
supplies multiplicity even without any positive conditional
deficit. Section 6 includes weighted conditional payments.

## 1. Assigning conflicts before choosing a partition

For $x\in O=V(G)-T$ put in its record $D_x\subseteq T$

1. every bare neighbour in $T$,
2. both other vertices of every triangle through $x$ having
   two points in $T$,
3. $t$ for each triangle $txy$ with $t\in T$, $x,y\in O$
   assigned to $x$.

Every record is nonempty by maximality of $T$, even without
the third rule. Every recorded point is an actual neighbour.

For a partition $\pi$ of $T$ let $q(\pi)$ count records meeting
at least two parts. For each part $A$ put
$$
                 V_A=A\cup\{x:D_x\subseteq A\}.
$$
Every originally safe selection in $V_A$ can take all of $T-A$.
Indeed an original conflict crossing to $T-A$ would have an
exterior point in $V_A$ recording a label in $T-A$. For a
triangle with two exterior points it is enough that **one**
records the label. Hence the frozen rank of $V_A$ is $|A|$.
Intrinsic safety in $G[V_A]$ implies original safety.

For at least two parts, smaller-cap comparison gives
$$
   |V_A|\le M(|A|),\qquad
   q(\pi)\ge n-\sum_{A\in\pi}M(|A|).                              \tag{1}
$$
If the second inequality fails, a part violating the first
one gives the promised induced counterexample. No supporting
tip outside that part has been imported into the smaller graph.

There is an exact way to minimize $q(\pi)$ for a **fixed** split
into any number of parts. First charge every outsider whose
record under rules 1 and 2 already crosses. Each other outsider
has one determined part. On these remaining points draw $xy$
for every triangle $txy$ of rule 3 with the part of $t$ different
from both determined parts. Add the minimum vertex cover size
of this graph to the first charge. Indeed each such edge forces
at least one further crossing record. Conversely assign these
triangles to cover endpoints, triangles meeting an already
charged point to that point, and every remaining triangle to a
point in its label's part. This also applies with forbidden
interiors by treating them as already charged at zero cost.
The optimizing assignments for different partitions need not
agree. In the next section a single assignment is fixed throughout.

## 2. One partition for all layers

Exclude any $z$ outsiders from use as interiors and let $q_0$
count only surviving crossing records. Give the possible edge
$ij$ on labels colour $x$ whenever $i,j\in D_x$ and $x$ survives.
Use each colour at most once globally. The minimum total number
of missing edges in $b$ forests relative to $b$ spanning trees is
$$
           \max_\pi \{ b(|\pi|-1)-q_0(\pi)\}.                       \tag{2}
$$
The cut bound follows by counting internal edges. For sufficiency
use $b$ disjoint copies of the label graph with shared colours.
For any partition in each copy the common refinement on $T$ has
at least as many parts as any one partition. Its crossing colours
are exactly the union of the crossing colours. Thus adding as
many universal dummy colours within copies as in (2) pays all
simultaneous partition demands. The
[rainbow forest proof](TreeContacts.md#3-one-spanning-tree-of-distinct-witnesses)
on the disjoint copies gives all the trees. Drop dummy edges.
A colour $x$ realizes the path $i,x,j$.

Take **any** maximizing partition $\pi$ in (2), with $r$ parts.
Refining one part $A$ into $s$ pieces must introduce at least
$b(s-1)$ fresh crossing colours. They all had records contained
in $A$. Applying the zero-shortage case on $A$ gives $b$ full
trees there, using only such private colours. Different parts
have disjoint colour supplies. This proves the internal assertion,
including singleton parts with empty trees. In particular choosing
these private trees never requires an interior used in another
part, even one carrying many triangle assignments.

## 3. The number and sizes of parts

For $r>1$ write the sizes as $a_1\ge\cdots\ge a_r$ and put
$B=z+b(r-1)-e$. Equations (1) and (2), compared to the one-part
test, give
$$
        M(C)-\sum_i M(a_i)\le B .                                  \tag{3}
$$
For **any** subcollection of parts with total size $s$, disjoint
union bounds $M(s)-\sum_{\rm sub}M(a_i)$ by the same $B$.
For a quantitative bound write $R(t)=\max_{1\le j\le t}M(j)/j$.
All parts of size at most $t$, of total size $s_t$, satisfy
$$
               M(s_t)-s_t R(t)\le B .                              \tag{4}
$$

Here are details of the growth estimates. Use only classical
$M(j)=\Theta(j^2/\log(2+j))$ as in
[RankLoss](RankLoss.md#1-the-price-through-a-vertex).
In particular $R(t)=O(t/\log(2+t))$. For an absolute large $K$,
when $s\ge Kt$ one has $sR(t)\le M(s)/2$, since the ratio is
$O((t/s)(1+\log(s/t)))$. Thus
$$
        s_t=O(t+\sqrt{B\log(2+B)}).                                \tag{5}
$$
Also $r=O(1+\sqrt{B\log(2+B)})$. To see this, if at least half
the parts have size at most $r$, their mass could be only of
order $r$, where (5) alone does not suffice. Instead apply (5)
at $t=\lfloor r/(4K)\rfloor$ for large $r$, using the explicit
alternative $s_t<Kt$ or $M(s_t)\le 2B$. If at least half the
parts are this small, $s_t\ge r/2$ forces the second alternative.
Otherwise at least half exceed $t$. Merging all parts in decreasing
order gives
$$
                 C-a_1\le B+2                                     \tag{6}
$$
by the [ordinary merge](CrossingErasures.md#6-rigidity-at-partition-gap-one)
$M(u+v)\ge M(u)+M(v)+u+1$ for $1\le u\le v$, $v\ge3$.
The merges before the running sum reaches three lose at most
two units of the smaller-size charges if all earlier sizes are
one, or at most two in the initial merge starting at size two.
Use disjoint union for those steps. So in the second case
$B+2=\Omega(r^2)$ as required.

Substituting $B\le z+br$ now yields
$$
         r=O(1+b\log(2+b)+\sqrt{z\log(2+z)}).                       \tag{7}
$$
Indeed for $z\ge br$ this follows immediately, and otherwise
$r=O(1+b\log(2+br))$ implies the stated estimate by dividing
by $b$ and absorbing the logarithm of $r/b$. For $z=0$,
(6) and (7) give the single large part in the introduction.

For the linear-size conclusion, take $b=\lfloor c C/\log C\rfloor$
and $z\le c^2 n$. Here $n=\Theta(C^2/\log C)$, since deleting
one closed neighbourhood costs at most $C+1$ and drops the cap
by one. Indeed each neighbourhood is safe and every remaining
selection can take its centre. Now (7) gives $r=O(cC)$ for
fixed small $c$ and sufficiently large $C$, hence
$B=O(c^2 C^2/\log C)$ when $r>1$. By (5) with
$t=\lfloor cC\rfloor$, the small parts total $O(cC)$. Choose
$c$ sufficiently small in terms of $\epsilon$. At most $1/c$
larger parts remain, proving the claim. When $r=1$ it is immediate.

## 4. An exact obstruction to using all labels

For every $b$ the failure of $b$ spanning trees on all labels
requires a nontrivial partition satisfying
$$
 e+M(C)-\sum_i M(a_i)\ \le\ z+b(r-1)-1 .                           \tag{8}
$$
For the same partition the unused order in its private pieces
satisfies the identity
$$
       \sum_i (M(a_i)-|V_{A_i}|)
           =q(\pi)-e-M(C)+\sum_i M(a_i).
$$
Thus a small cut forces actual near-extremizers on the individual
parts when (8) has little slack. For a single exceptional label against the rest, the zero-veto
price is at least $e+M(C)-M(C-1)-2$ colours since $M(1)=2$.
It rises by one if its private piece is just the label. No
monotonicity of individual Ramsey jumps is used.

## 5. Reserving the actual triangle witnesses

There is a stronger version at the linear-size scale. A path
$i,x,j$ can reserve **all exterior vertices of the conflicts
certifying its two contacts**, with disjoint reservations across
all trees. This time we choose which endpoint of a triangle
records its label during construction. At least one of the two
contacts is certified by rule 1 or 2. The partition need not be
the private-colour partition in §2.

Fix one base label $i(x)$ at each outsider using just rules 1
and 2. Offer paths from $i(x)$ through $x$ to any different
base label, reserving $x$ only. For a triangle $txy$ of rule 3,
offer $i(x),x,t$ when $i(x)\ne t$, and the analogous path
through $y$ when $i(y)\ne t$. Either choice reserves both $x,y$.
All choices together are compatible with one final assignment
of the used triangles because reservations are disjoint.

Outside the $z$ forbidden points, greedily take any inclusion-maximal
packing with disjoint reservations **whose edge multigraph on $T$
is a union of $b$ forests**. Allow repartitioning selected edges
between forests at each step. There are at most $b(C-1)$ selected
edges. On this multigraph use (2) with each edge given its own
colour, available in every layer. The shortage is precisely
$b(C-1)$ minus the number of selected edges by feasibility.
Choose a maximizing partition with the most parts. It refines
every other maximizing partition. Indeed the common refinement
and the join have at least the original total number of parts
by counting edges and components of the block intersection
graph. The total number of crossing edges cannot increase, since
an edge crossing the join crosses both and one crossing the
refinement crosses at least one. Thus the refinement also
maximizes.

As in §2 every part supports $b$ full trees using internal selected
edges. No offer on unused points can cross this partition. Such
an edge would cross every maximizing partition and lower the
shortage by one by (2), allowing all selected edges and the
new one, contrary to maximality.

Remove the forbidden points and all reservations, at most
$z+2b(C-1)$ points in total. Every remaining base record lies
within one part. Each triangle $txy$ with both outsiders remaining
has $t$ in the part of **both** their base labels, by the two
offers. Assign any triangle meeting a removed outsider to such
an outsider, respecting already used witnesses. No remaining
record crosses. Hence (3) holds for this partition with
$$
                  B=z+2b(C-1)-e
$$
if it has more than one part. Formula (5) gives the same
linear-size conclusion by taking $b=\lfloor c^2 C/\log C\rfloor$,
$z\le c^2 n$, and $t=\lfloor cC\rfloor$. Thus after any such
veto one packing still reserves witnesses for $\Omega_\epsilon(n)$
paths on the large parts. No assertion of disjointness on the
labels themselves is intended. This argument pays for **all**
reservations, so it does not give the earlier single-large-part
estimate at growing $b$.

## 6. Weighted labels after a conditional payment

Take a safe root set $R$ and disjoint labels $T$ with $R\cup T$
safe. Allow $R=\varnothing$. Suppose positive integral weights
$w_i$ satisfy
$$
 |S|+\sum_{i\in S\cap T}(w_i-1)\le C
       \quad(R\subseteq S,\ S\text{ safe in }G),
 \qquad w(T)=C-|R|=:c .                                          \tag{9}
$$
Thus **one actual selection saturates the price**. For the
one-root hypothesis of [LayeredRoutes](LayeredRoutes.md), if
the bound through the full label set is attained, extend the
labels by the remaining points of that selection with weight one.
The enlarged labels need not be independent.

Delete $K$ outside $R\cup T$ hitting every original forbidden
set touching $R$. One may take all neighbours of $R$ outside
$R\cup T$. On the remaining vertices outside $R$, keep statuses
frozen in $G$ and use the same record rules with labels $T$.
No outsider has an empty record since it could otherwise join
$R\cup T$, contradicting (9).

For each private piece every originally safe selection there
can take $R$ and all other labels. Its weight (one on outsiders)
is at most $w(A)$ by (9). In the induced graph of the piece
replace each label by $w_i$ independent copies, with all contacts
over edges. Every intrinsically safe selection projects to an
originally safe one, since original bare edges remain bare and
original triangles lift completely. Thus the order including
copies is at most $M(w(A))$ on every proper part. Consequently
(1) holds with part sizes $w(A)$ and order
$$
                 N=n-|R|-|K|+c-|T| .
$$
The paths still use **physical labels and physical outsiders**.
The copies are used only for smaller-cap comparison. Equations
(3)–(7) apply to weights with $C$ replaced by $c$, $e$ by
$N-M(c)$, and in (7) $z$ increased by $(M(c)-N)_+$.
In bounding $r$ one may use $r\le |T|\le c$.
For a single root with the stated neighbourhood deletion the lost order relative to $M(C-1)$ is at
most $C+1$. In particular, for fixed $\epsilon$ the linear-scale
conclusion still holds in **weight**. It does not guarantee that
many distinct labels when weights are large.

The unconditional result is at $R=\varnothing$ with all weights
one. The remaining issue is to exploit the forced trees for a
reduction when no partition violates (1). A selected path
certifies actual adjacencies to a recorded outsider. It need
not give a bare edge or a simultaneous exchange of its endpoints.

[Checks](record_forests.py) test the assignment minimum, private
rank argument, and simultaneous packing against direct search.
