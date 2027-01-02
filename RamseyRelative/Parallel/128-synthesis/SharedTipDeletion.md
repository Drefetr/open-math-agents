# Spending the surplus on a common deletion

The order part of [TipCompression](TipCompression.md) is dominated by a simpler construction. One may spend the whole surplus on deleting common neighbours, then use ordinary lists. This works for adjacent pivots too. The fixed-size mark comparison in that note is a separate question since a further deletion changes the mark bill.

More importantly, **many pairs can share the deletion even when no two individual deficits cover the opening**. Section 3 gives a bipartite test with a single common order on the surviving tips. Section 4 separates it from all full-copy assignments on the input.

## 1. The two-pivot price

Let $H$ be four-clique-free of safe cap at most $C$, with $k=L(C)-|H|$ where $L$ is maximum order ($M$ below the least failure). Safety excludes triangles and bare edges in the graph being used. For distinct $x,y$ put $K=N(x)\cap N(y)$, $t=|K|$. Let $d_i$ be $C$ minus the largest safe size through $i$ and $a$ the corresponding deficit through both, infinite if impossible.

Write $n=d_x+d_y$. If $n>k$, then
$$
 \boxed{\quad a\le k,\qquad t\ge a+1+n-k.\quad}                  \tag{1}
$$
In particular this credits the full $n-k-1$ beyond $a+2$, with no condition on edges in $K$.

First $d_i\le k$ by adding $k+1$ independent twins at $i$. More generally, ordinary independent blow-ups preserve the status of every projected edge and every safe selection projects to a safe set. Split $k+1$ extra copies between the two pivots within their deficits. An excess must project through both, proving $a\le k$.

Here is a direct **order gain** if $t\le a+n-k$. Delete any $\min(t,n-k-1)$ common points. At most $a+1$ remain. Line them up in $a+1$ slots, padding with blanks. On each side install $d_i$ copies. Index $j$ loses the first $j$ slots on the left and the last $j$ on the right, retaining the rest of its old neighbourhood in the remainder. Keep all opposite copy edges if $xy$ is present. Otherwise add just those for which the two indices sum to at least $a+1$. Every such high-sum edge is bare, since no common point remains on both rows. There are no triangles of copies. All triangles project to old triangles and no original bare edge gains support. Thus the output is four-clique-free.

For a selected side $i$ let $l_i,p_i,q_i$ be the least index, greatest index and number selected. From the old part of a safe selection restore each missing represented pivot by its least copy, dropping the old selected contents of its lost slots. This is safe in $H$. Indeed each original conflict on the restored set would occur on its representatives, including an edge or triangle using both pivots since original opposite adjacencies were kept. The net cost is at most $l_i-1$ per occupied side. An excess would give an old safe set through all represented pivots with deficit strictly below
$$
 \sum_i(q_i+l_i-1)\le\sum_i p_i .
$$
A single side contradicts $p_i\le d_i$. Both contradict $p_x+p_y\le a$ by bareness of the high-sum edges. The net gain is at least $k+1$.

## 2. A robustness consequence for every deletion

Take any $Z$ outside the pivots. Recompute $a(Z),n(Z)$ intrinsically in $H-Z$. Applying (1) there gives
$$
 n(Z)>k+|Z|\quad\Longrightarrow\quad
 a(Z)+n(Z)\le k+t-1+|Z-K| .                                   \tag{2}
$$
Thus even without deep pivots at the start,
$$
 n(Z)\le\max\{k+|Z|,\ \lfloor 2(k+t-1+|Z-K|)/3\rfloor\},
$$
since $a(Z)\ge n(Z)/2$. For example, in a maximum-order graph deletion of **any** subset of at least $\lfloor 2(t-1)/3\rfloor$ common neighbours leaves the sum of individual deficits at most the deletion size.

If (1) is tight in its second bound, every deletion of up to $n-k-1$ common points leaves **all three** conditional optima unchanged, even with newly bare edges. Indeed each deficit is nondecreasing, so (2) still applies and admits no increase. More generally their total increase on this range is at most the slack in (1).

## 3. Shared deletion across an arbitrary bipartite graph

In the same $H$ take independent labels $A$ and a bipartite graph $Q$ on them with specified shores. For each label prescribe a positive integer $h_i$. Assume every safe $S$ in $H$ satisfies
$$
 C-|S|\ \ge\ \alpha_h(Q[S\cap A]),                               \tag{3}
$$
where the right side is the maximum sum of $h_i$ on an independent subset. Write $K_{ij}$ for its common neighbourhood in $H$.

Choose any deletion $Z$ outside $A$ and a single ordered list of distinct surviving exterior vertices, with blanks allowed. For every edge $ij$ and indices $1\le p\le h_i,1\le q\le h_j$ with
$p/h_i+q/h_j>1$, require that its surviving common points be covered by the first $p$ and last $q$ slots together, with $i$ on the left. Prefixes or suffixes longer than the list take the whole list. Then
$$
                        \sum_i h_i\le k+|Z| .                    \tag{4}
$$
The assertion remains true using (3) just on intrinsic safe sets of $H-Z$.

Indeed install $h_i$ copies at each label using those prefix and suffix losses. Join across each edge of $Q$ precisely for the indicated index pairs. These joins are bare by coverage and bipartiteness. The independent labels ensure none of the old labels is lost, and no new triangle involves two copies. The same restoration produces a safe $S$ in $H-Z$ containing all occupied labels, with deficit strictly below $\sum p_i$ in case of excess. Use $p_i=0$ at absent labels. Across every edge the fractions $p_i/h_i$ sum to at most one. For uniform $u\in(0,1)$ select left labels with $u<p_i/h_i$ and right labels with $u>1-p_i/h_i$. This gives an independent subset of the occupied labels of expected weight $\sum p_i$, contradicting (3). This proves (4) by order.

**Uniform consequence.** For $h_i=h$ let $U=\bigcup_{ij\in E(Q)} K_{ij}$. Delete all but at most $h+1$ points of $U$ and put the survivors in $h+1$ slots. All required pairs have $p+q\ge h+1$. Consequently
$$
 h|A|>k\quad\Longrightarrow\quad |U|\ge h|A|-k+h+1.              \tag{5}
$$
The same holds on every subset of labels satisfying its own price (3). Alternatively for a matching one may keep **separate** lists of $h+1$ surviving tips per pair with the same $Z$, since each label has just one list. Thus (4) charges the minimum common deletion leaving at most $h+1$ tips on each pair. In general one may use a separate list per connected component.

## 4. A family where shallow pairs suffice collectively

Fix $h\ge2$, $q\ge1$ and $r$ large enough that $k=2hr-q-1\ge 2h+2q+2$ and $hr>2q$. Use $r$ pairs of independent labels $x_i,y_i$. Each pair sees its own $h+1$ common independent neighbours. Give each $x_i$ one private leaf. Add $q$ independent points adjacent to all labels. There are no other edges. All edges are bare.

The exterior is a maximum of size $C=(h+2)r+q$. Using any labels loses the $q$ shared points. Locally a pair costs $h+1,h,h$ net places for $x_i$ alone, $y_i$ alone or both. Thus (3) holds with $Q$ the matching and uniform $h$. Every individual deficit is at most $h+q+1$, so **no two vertices** meet the hypothesis $d_x+d_y>k$. Full copies anywhere can gain at most $hr+q\le k$, since the exterior maximum forbids copying any exterior point and the all-label selection has deficit $hr+q$.

Delete the $q$ shared points once. Use the local $h+1$ slots on each component. The output gains $2hr-q=k+1$ at unchanged cap. Paying for the $q$ points separately per pair would lose $(r-1)q$ places. This is a trial budget on a below-order control, not an assertion that its actual slack is $k$.

[Checks](shared_tip_deletion.py) test intrinsic restorations with adjacent and nonadjacent pivots, the threshold rounding and the family. The unresolved step is to obtain a violating family at actual Ramsey order. The individual-depth condition has been replaced in (3) by a simultaneous price, which can itself fail.
