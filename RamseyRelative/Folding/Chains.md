# Counting successive folds by odd cycles

A **fold** of a degree-two vertex deletes the centre and identifies
its neighbours, keeping the union of their external neighbourhoods.
It is admissible when the new graph is triangle-free. Here all input
graphs are simple and triangle-free. A graph is **critical** if deleting
any edge increases its independence number. The results count folds,
without counting other repairs.

## An exact count on critical graphs

Write $V_2$ for the original degree-two vertices. In a critical graph $H$
the maximum number of successive admissible folds, including folds at
vertices created on the way, equals

$$
 \boxed{\displaystyle
 f(H)=\max\left\{|U|:\ U\subseteq V_2,\ U\text{ independent},\
       2|U\cap C|\le |C|-5\quad\text{for each odd cycle }C\right\}.}
 \tag{1}
$$

All cycles here are simple. Every feasible set can be folded **in any
order**, always using the named original centres. Conversely a dynamic
sequence has a representative of the same length with this property,
and even the same final graph up to relabelling. The feasibility
constraint prohibits touching a five-cycle and allows at most one
selected vertex per seven-cycle, two per nine-cycle, and so on.

### A simultaneous criterion on arbitrary graphs

Take an independent set $U\subseteq V_2$. Make a multigraph $B$ on
$V(H)\setminus U$ with a labelled edge between the two neighbours
of each $v\in U$. Parallel edges count as a cycle. There is a sequence
folding these original centres once each and no other vertices if and
only if

1. $B$ is a forest, and
2. contracting its components in $H-U$ gives a loopless triangle-free
   graph, allowing repeated edges to be coalesced.

Indeed after processing any subset, its auxiliary edges represent
exactly the identifications made. A cycle would cause its last centre
to have coincident neighbours, so a forest is necessary. In a forest
each remaining centre still has degree two. A triangle at an intermediate
step with no remaining centre maps to a triangle or a loop at the end.
One using a remaining centre has an opposite edge that would become a
loop. Two remaining centres cannot be adjacent. Thus the final test
suffices at every step in every order.

A cycle of $B$ is exactly an alternating even cycle of $H$ with every
other vertex in $U$. Condition 2 in the presence of condition 1 is
equivalent to the odd-cycle inequalities of (1). Contracting along
a cycle $C$ removes $2|C\cap U|$ of its edges, giving a closed walk of
the residual length. Odd lengths one and three are impossible.
Conversely lift a quotient loop or triangle, choosing an original
edge for each quotient edge and connecting the two endpoints in
each visited component by the unique path of its tree. Each tree
edge lifts via its own centre, so the resulting cycle is simple and
odd with residual length one or three. For a loop its original edge
joins distinct vertices of the same component.

In particular a set of individually admissible centres at mutual
distance at least four works on any graph. The forest is a matching,
and any odd cycle of length $2j+3$ with $j\ge2$ selected centres
would have length at least $4j>2j+3$. This gives a lower bound by
greedily picking eligible vertices and excluding their distance-three
balls. At distance at least three only a seven-cycle with two selected
centres or a nine-cycle with three can obstruct the same argument.

### Criticality makes the criterion exact

First, any independent set of degree-two vertices in a critical graph
has an auxiliary forest. Otherwise take the centres $A$ and alternating
neighbours $B'$ on an auxiliary cycle. All neighbours of $A$ lie in
$B'$ and the cycle gives a perfect matching between the two sets.
Thus $\alpha(H)=|A|+\alpha(H-(A\cup B'))$, using $A$ to attain the
matching bound. Erasing a cycle edge outside the chosen matching
preserves that bound, contrary to criticality.

Next let $v$ have neighbours $x,y$. They have no other common neighbour
$w$. Otherwise a witness of size $\alpha(H)+1$ after erasing $xw$
contains $x,w$ and omits $v,y$. Replacing $x$ by $v$ contradicts
the original cap. Hence all edges except $vx,vy$ survive bijectively
in the folded graph. An admissible fold preserves criticality since
erasing any surviving edge commutes with folding and the independence
number falls by exactly one on both graphs. Every unaffected degree
is unchanged. Both neighbours have degree at least two, since a leaf
at $x$ would make $vy$ noncritical by replacing $v$ by $x$ in a
witness. The merged degree is $\deg(x)+\deg(y)-2$.

Induct on the length of a dynamic sequence. Fold $v$ first, creating
$z$, and normalise the tail to an independent set $U'$ in the new
graph. If $z\notin U'$, use $\{v\}\cup U'$ in the original graph.
If $z\in U'$ then $x,y$ both had degree two. Write $a,b$ for their
respective other neighbours. They are distinct. Process $z$ first
in the tail, as allowed by the simultaneous criterion. In the original
graph use

$$
                   (U'\setminus\{z\})\cup\{x,y\}
$$

instead. These are independent original degree-two vertices, since
$U'$ avoids $a,b$. The folds at $x,y$ identify $a,v,b$ and remove
$x,y$, producing the same graph as folding $v,z$, which identifies
$a,b$ and removes the whole middle path. The final quotient is
therefore the same, and the forest criterion ensures all intermediate
graphs are legal. This proves (1).

## A stronger restriction when the graph is blocked

Use the [blocker property](../Traces/Blocker.md) at exact independence
number, that every independent set misses some maximum. It descends
through a fold. Indeed an independent transversal of the maxima in the
folded graph lifts unchanged if it omits $z$, and otherwise by replacing
$z$ with $x$. This hits every original maximum. A maximum containing
both $x,y$ projects to one using $z$. Any other maximum contains exactly
one of $v,x,y$ and projects by dropping that vertex.

**In a blocked critical graph every admissible centre is on a seven-cycle.**
In fact for every $a\in N(x)\setminus\{v\}$ and
$b\in N(y)\setminus\{v\}$, the path $a,x,v,y,b$ extends to such a cycle.
The vertices $a,b$ are distinct by criticality and nonadjacent by
admissibility. If no edge joins $N(a)\setminus\{x\}$ to
$N(b)\setminus\{y\}$, then
$$
  \{v\}\cup(N(a)\setminus\{x\})\cup(N(b)\setminus\{y\})
$$
is independent. In a maximum missing it, replace $x$ by $a$ if
present, and $y$ by $b$ if present. The replacements are new and see
no remaining vertex. Add $v$, a contradiction. Such a joining edge
therefore exists, and closes the required seven-cycle. No internal
vertex of this return path is on $a,x,v,y,b$ by the absence of a
square through $v$ and the exclusion of a five-cycle there.

Compress $V_2$ into the components of $H[V_2]$. Each is a path or
a cycle and each cycle of $H$ meeting one contains it in full.
For general critical graphs (1) can use a variable per component,
bounded above by its independence number, replacing $|U\cap C|$
by the sum on the components contained in $C$. Distinct components
have no edges between them and all counts up to the individual
bounds are attainable. In the blocked critical case these variables
are **zero or one**, since each component lies on a five- or seven-cycle.
Only the components off all five-cycles need be considered.

## Order matters even with criticality

Start with a four-vertex complete graph, and replace the edges
$01,02,12,23$ by paths of length three with distinct internal vertices.
This connected triangle-free graph has order twelve, independence five
and all edges critical. Subdividing an edge twice raises independence
by one by the path identity. For these subdivisions it preserves
criticality at each step. Old edges follow by commutation. For the two end edges of
the path, erasing one permits a witness for the old erased edge
together with the now available internal vertex. For the middle edge
one needs a maximum avoiding both original endpoints. In this example
choose another branch vertex and one compatible internal vertex per
other elongated edge.

Shorten a path of length three by folding an internal vertex. Starting
on $23$ leaves just the elongated triangle $01,02,12$. Each surviving
degree-two vertex now lies on a pentagon using branch 3, so this stops
at one. Starting on $02$ and then $12$ leaves the disjoint elongated
edges $01,23$ and stops at two. Both orders are legal since each
intermediate original triangle has at least one elongated edge.
The triangle on $0,1,3$ initially has length five, preventing any fold
on $01$, and the triangle on $0,1,2$ has length nine. Together with
the seven-cycles on $0,2,3$ and $1,2,3$, formula (1) bounds the depth
by two. This starting graph is critical but **not blocked**. The example
does not settle confluence under the extra blocker hypothesis.

## Allowing old-edge deletions

Let $f(H)$ now denote the dynamic fold maximum for any triangle-free
graph, computed as zero if no fold is admissible, and otherwise
$1+\max_v f(H_v)$ over the admissible first folds $H_v$. If arbitrary
old-edge deletions preserving the current independence number may be
interleaved with folds, the exact maximum becomes
$$
      \max_{K\subseteq H\ {\rm spanning},\ \alpha(K)=\alpha(H)} f(K).
$$
Indeed lift an edge deletion through the immediately preceding fold
by deleting every preimage of the erased edge, leaving the two central
spokes. The same fold remains admissible and gives precisely the
desired result. The fold identity proves that the lifted deletion
preserves independence, including all intermediate single-edge erasures
by monotonicity. Iterate to commute all erasures to the start.
A fully critical starting reduction gives a computable lower bound
via (1). Taking only critical reductions can lose folds. On a
three-vertex path the unique centre is eligible, but the critical
reductions with unchanged independence are one edge plus an isolate.

See [chains.py](chains.py) for direct controls on the simultaneous
criterion, dynamic normalisation, the seven-cycle property, and
the two different stopping depths. No small-graph control is used
as an assumption in the proofs.

## Mixed charges for a fixed independent set

There is also an exact rule combining folds with the
[closed-neighbourhood removals](Credit.md). Take an independent set
$T$ of $t$ original degree-two vertices in a critical graph. Use each
named centre once, either folding it when legal or removing its
current closed neighbourhood. No other moves are counted in this
rule. Keep the nontrivial components of the auxiliary forest on
$V(H)\setminus T$ whose edges are labelled by $T$.

Select $h$ components to remove. Delete all their labelled centres
and all their auxiliary vertices. In this induced remainder test
the odd-cycle inequalities of (1) on the remaining centres. Then the
**minimum total order cost** over the prescribed moves is
$$
                    2t+\min h,                              \tag{2}
$$
where the minimum is over selections passing that test. Selecting
every component is always feasible. Each unit of $h$ can remove
several obstructions on other components at once.

Indeed, a tree with $s$ labelled edges has $s+1$ auxiliary vertices.
Removing all its centres by closed-neighbourhood deletions erases
exactly $2s+1$ vertices. Other trees have disjoint vertices so
their centres keep degree two, and the auxiliary forest criterion
checks that the remaining folds succeed, each costing two. Every
step releases at least one cap unit.

Conversely, in any admissible interleaving call a component removed
if even one of its centres undergoes a closed-neighbourhood removal.
Folded edges have their endpoints identified, and each removed edge
has both endpoints gone by the end, including any endpoint already
lost earlier. All endpoints in a removed tree therefore disappear by
connectedness. A tree using only folds retains exactly one representative.
The resulting graph is precisely the quotient after removing all the
removed trees first. No additional loops arise since identification
in a surviving tree is the same as in the original sequence, and
the quotient is triangle-free. Hence the selected trees pass the
criterion. This proves (2), including that partial folding within
a removed component costs just as much as erasing the component first.

For $2t\le C$ the gain from the single matching merge is at least
$L(t)-2t+t-\min h$ with the notation of Credit. For instance take
the graph above after shortening $23$, with the three elongated
edges $01,02,12$ remaining. Take the centre on $01$ next to 0 and
the centre on $02$ next to 2. Both initially lie on pentagons.
Removing the first closed neighbourhood deletes 0 and breaks the
only pentagon through the other centre. This gives a fold at the
latter centre and total cost five in place of six. The cap is four
and the two released units pay a gain of two via a pentagon block.

## Constructing a longest sequence without listing the cycles

[plan.py](plan.py) implements (1). Start with one maximum independent
set of the original degree-two vertices. In each path or cycle component
any smaller count can be realised by a subset of those representatives.
Every cycle of the host uses all or none of each component, so this
restriction does not change the optimum. The endpoint-first greedy
choice is exact on paths, since a maximum can always take a given
endpoint. A cycle can begin at any vertex by symmetry.

For a candidate subset with indicators $s_i$, give every edge $ij$
length $1-s_i-s_j$. These are zero or one by independence. Their sum
around a cycle is exactly its residual length. Make two copies of
each vertex, traversing an edge to the other copy class each time.
An odd closed walk of cost at most three exists exactly when some
vertex reaches its other copy at cost at most three. Any such walk
contains an odd simple cycle of no larger cost by splitting at
repetitions and using nonnegativity. This detects precisely the
violations of (1), using zero-one breadth-first searches.

Every feasible subset of a violating candidate must drop some
selected vertex on the returned walk. Branch over those deletions
and retain the largest feasible answer. The search can be exponential.
The final list uses original labels and the script replays it through
the actual sequence of quotient graphs. The default entry point
checks criticality directly, also a potentially costly test.

For example from this directory in Python, using bit-mask adjacency rows,

~~~python
from plan import longest, edges_split
h = edges_split([(0,1), (0,2), (1,2), (2,3)])
centres, remainder = longest(h)
assert centres == [6, 8] and len(remainder) == 8
~~~
