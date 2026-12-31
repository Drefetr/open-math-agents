# Split pivots and simultaneous overlap witnesses

**Result.** In a graph of maximum order at cap $C$, delete $k$ vertices. Choose two surviving pivots at mutual distance at least three. Take any independent set of columns each at distance at least four from both pivots, with all distances measured after deletion. Join two columns in $B$ when they share a surviving neighbour. Then
$$
         \boxed{\quad \max_{U:\ B[U]\ {\rm triangle\!-\!free}} |U|\le k.\quad}       \tag{1}
$$
In fact **every** larger pool forces a triple of pairwise overlapping columns in a single safe set through both pivots, with an additional column required for each unit of deficit. The pivots can have incompatible rows. This is a restriction on the common far region after arbitrary deletions, independent of the cap. Section 4 separates it from assigning columns to hubs.

## 1. Two copies with separate obligations

Work in any four-clique-free $H$ of safe rank at most $C$ and order $L(C)-k$ as in [DistanceRecovery](DistanceRecovery.md). Safety forbids bare edges and triangles. This includes the intrinsic remainder after $k$ deletions at maximum order, even when $L(C)>M(C)+1$. Write $a,b$ for the pivots and $U$ for a chosen column pool. Use open neighbourhoods $J_i$ in $H$.

It suffices for the upper bound that all labels together be independent, that $J_a,J_b$ be disjoint and both miss all column rows, and that each pivot-column pair be legal. A legal union is safe with every bare neighbour of either label isolated within the union. The distance assumptions imply these tests. There is **no legality test on the pivot pair**.

Replace every $i\in U$ by two sites $a_i,b_i$ attached respectively to $J_a\cup J_i,J_b\cup J_i$. Keep both original pivots. Add the following edges.

* Join $a$ to every $b_i$ and $b$ to every $a_i$.
* Join $a_i$ to $b_j$ exactly when $i\ne j$ and $J_i\cap J_j=\varnothing$.

The added edges in these bullets are bare by bipartiteness and disjoint rows. A four-clique cannot use two sites or a site and a pivot. One site with three exterior points is excluded by legality. No old bare edge in the exterior gains a tip. A selected site allows simultaneous return of its column and its named pivot to the selected exterior. Bare neighbours are excluded and every selected link edge would form a triangle with the site. All returns work together by independence. The output $F_U$ has gained $|U|$ vertices.

## 2. Which selections can cause excess?

For $T$ safe in $H$ write
$$
 D_U(T)=\{i\in U\cap T:\ J_i\cap J_j\ne\varnothing
                     \text{ for every }j\in(U\cap T)-\{i\}\}.
$$
These are the universal vertices of the overlap graph on the selected pool. With $s$ denoting safe rank,
$$
 \max(s(H),s(F_U))\ \le\
 \max\big(\{s(H)\}\cup
    \{|T|+|D_U(T)|-2:\ T\text{ safe in }H,\ a,b\in T\}\big).            \tag{2}
$$
**Equality holds under the distance assumptions.**

Indeed a selection using only one side of the array can return its columns one for one. If both sides occur, both original pivots are absent. Restore both and every distinct selected column, keeping the exterior, to obtain $T$. Each doubled column sees every other selected column in $B$, since a disjoint pair would have an installed edge between opposite sites. Thus the gain over $T$ is at most $|D_U(T)|-2$.

Conversely take $T$ on the right. Remove the pivots and the columns in the pool, take the $a$-copy of each removed column, and also take the $b$-copy of every member of $D_U(T)$. No site edges conflict. Under the distance assumptions each pivot row is anticomplete to each column row. Thus every row edge at a site already passed the corresponding link test in $T$. Each originally marked pivot or column contact at a used site retains a tip in its row. Each formerly marked exterior edge retains its old tip or a copy of it, whether selected or not. Hence the selection is safe and has the stated size. For mere legality an additional marked edge between the two rows may impose an extra link test, so only the upper bound is used.

If $|U|>k$, maximum order forces $s(F_U)>C$. Consequently there exists one $T$ through both pivots such that
$$
                        |D_U(T)|\ge 3+C-|T|.                          \tag{3}
$$
This implies (1) because $D_U(T)$ is a clique. In particular if $k=2$, **every independent triple** in the common far region is pairwise at distance two and occurs with both pivots in a single original maximum avoiding the deletions. Indeed apply (3) just to that triple. A safe set in the intrinsic remainder is originally safe. For arbitrary $k$, (3) tests all subsets of the same pool, allowing different actual witnesses. It strengthens the [copy formula](CrossSites.md) by charging two pivots without requiring a site on their union.

## 3. Disjoint physical certificates

Fix the metric hypotheses, a pool of $n$ columns, and the original remainder $H$. Form the following records for every $H$-safe $T$ through the pivots. Choose $3+C-|T|$ columns of $T$ in the pool that form a clique in $B$. Record these columns and one actual common neighbour per pair, identifying repeated points. Use all such choices. Every transversal of the records has size at least $n-k$.

Indeed discard the columns of a proposed transversal from the pool and delete its noncolumns from $H$. The recorded neighbours are outside the labels. Distances cannot decrease. If the total cost is less than $n-k$, (3) supplies a record avoiding the transversal, since the new safe set is safe in $H$ and the common neighbours survive. This argument also permits hitting records by additional points of $T$ **outside the labels** if those points are included in every corresponding record.

In particular take just a triple in each record and its three pair witnesses. If two witnesses coincide, that point alone serves all three pairs. Otherwise the triple and witnesses give a six-cycle. Use the family of all such reductions. Its transversal number is still at least $n-k$, since each original record contains a reduction. A maximal disjoint packing therefore contains at least $\lceil(n-k)/6\rceil$ vertex-disjoint stars or six-cycles for $n>k$. Disjointness includes the columns. Each triple occurs with both pivots in a safe selection as above, without claiming a common selection across the packing.

## 4. Why a fixed assignment can lose at every width

Let $B$ consist of $r\ge3$ disjoint odd cycles of length at least five, on $n$ columns. Add the two pivots. Give the $n+2$ independent labels $n-1$ universal common neighbours $S$. For each edge of $B$ add a private common neighbour of its ends. For each pair of columns, and for the pivot pair, install $n+3$ internally disjoint three-edge paths with fresh interiors private to that pair. No other edges are present. The graph is triangle-free.

After deleting $S$, each pivot-column distance is at least four, the pivots have distance three, and the overlap graph on columns is precisely $B$. The split operation gains $n$ against $n-1$ deletions. This family is therefore below maximum order.

On these labels any positive [hub construction](CrossSites.md) has to delete all $S$, since each centre requires a disjoint leaf row. With fewer than $n+2$ deletions no same-side pair becomes legal. A column centre can request only a single pivot as leaf. Adjacent column centres in a surviving cycle cannot use the same pivot, by the clique Hall test. If $x$ further deletions are made outside the labels, at least $r-x$ cycles remain intact, each requiring a noncentre column. Thus even counting both pivots as possible centres the gain is at most $n-r+x+2\le n-1+x$ for $x\le r$. Larger bills already cover all labels.

The [tree construction](TreeContacts.md) on these labels also needs to delete $S$ for any positive gain. At least two further deletions pay even its maximum $n+1$. With at most one further deletion the forest uses only pivot-column edges. For positive net gain it must have at least $n$ more terminals than components. Hence at most one column is absent or nonterminal, counting unused labels as singleton terminal components. More precisely with one component there is at most one nonterminal, and with two components all labels are terminals. At most one column can be adjacent to both pivots in the forest. In the two-component case a component with no pivot can only be a singleton. Exclude that singleton if present, or the nonterminal if present, and the possible connecting column. All remaining columns are terminal leaves at a pivot. Two such leaves at the same pivot with overlapping rows cannot close their length-two path by any permitted join. Thus they give a two-colouring of the remaining overlap graph. With zero further deletions at most two cycles were disturbed. With one further deletion positive net gain requires a single spanning tree with every label terminal, so only the connecting column and one deleted witness can disturb cycles. Either way an intact odd cycle contradicts the colouring.

The comparison concerns these base constructions on the designated labels. It does not assert resistance to every recovery method or proximity to Ramsey order. [Checks](split_pivots.py) compare the actual safe ranks with (2), including marked links. A universal contradiction still requires control of the common far region or its simultaneous witnesses.
