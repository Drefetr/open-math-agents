# Cyclic rows with incompatible columns

At maximum order, let three independent pivots and $n$ further labels together form an independent set. Delete $X$ outside the labels to make their neighbourhoods disjoint. Suppose each pivot can make a joint request with each further label after this deletion. Then
$$
                        |X|\ge 2n-3+e,
$$
where $e$ is the number of legal pairs among the three pivots. **No two further labels have to be compatible.** In particular this gives a slope of two in place of the [tree gain](TreeContacts.md) of $n+2$. The [full Ramsey template](RecoveryLayers.md) is stronger for large jointly legal families.

## 1. The general price

Take a four-clique-free $H$ of safe rank at most $C$ and order $L(C)-k$ as in [DistanceRecovery](DistanceRecovery.md). This uses maximum order, allowing $L(C)>M(C)+1$. Safety excludes triangles and edges on no triangle. All statuses are frozen in $H$.

Let $a_0,a_1,a_2,b_1,\ldots,b_n$ be independent together, $n\ge1$. Call these labels $I$. Put $J_v=N_H(v)-X$ for $X$ disjoint from $I$. A pair is legal when the union of its rows is safe and every original bare neighbour of either label in the union is isolated there. Assume pairwise disjoint rows and legality of all $a_i,b_j$. Write $e$ for the number of legal pivot pairs. Then
$$
                    k+|X|\ge 2n-3+e.                              \tag{1}
$$
Equivalently, for any chosen pivot pairs charge their count in place of $e$ and take a single minimum transversal of the following lists before trimming.

* Include singleton common neighbours for every two labels.
* Inside the neighbourhood union of each prescribed pair and each pivot-column pair include every triangle, bare edge and edge incident to a bare neighbour of either label.

For unmarked labels these are common points and the interiors of three-edge paths for the required pairs. Multiple disjoint label systems in a common independent set can sum their gains with one shared $X$. Disjointness of rows is needed only within each system.

## 2. The cyclic construction

Install a site $(i,j)$ requesting $\{a_i,b_j\}$ at every position of the three by $n$ array. With indices modulo three join
$$
                       (i,j)\sim (i+1,h)\quad\text{if }j<h.
$$
A triangle would require a cyclic strict increase. For each legal pair of pivots add a site requesting that pair, adjacent exactly to the full row of sites indexed by the omitted pivot. The extra sites are mutually independent and each sees an independent row. Joined sites have disjoint requests and hence disjoint exterior rows.

Every independent site selection requests at least its size in labels. Let $q$ count occupied array rows and $m$ count distinct occupied columns.

* With no array site selected, any subset of the three extra pairs has at least as many endpoints as pairs.
* For one occupied row there are $m$ array sites. At most two extras occur. One extra brings at least one more pivot and two bring both remaining pivots.
* For two occupied rows put them in cyclic order $i,i+1$. Every selected column index in the first is at least every selected index in the second. The rows overlap in at most one column, giving at most $m+1$ array sites. At most one extra occurs, so the $m+2$ labels suffice.
* For three occupied rows every selected column index must be the same by cyclic comparison. There are three array sites and no extras.

Remove $X$ and $I$, attach each site to the trimmed union of its requested rows and add the displayed site edges. By disjointness these edges are bare. No four-clique can use two sites, and the legal rows exclude one with a single site. No surviving original bare edge receives a tip. An output-safe selection therefore has an independent site part and an originally safe old part. Return all requested labels to the latter. Their bare neighbours are excluded by bare site contacts and any selected link edge would make a triangle with the requesting site. Independence handles all simultaneous returns. Thus the cap is preserved, and the gain before paying $X$ is $3n+e-(n+3)$, proving (1).

One can add the [deficit layers](RecoveryLayers.md) to the right of (1) using legal trimmed requests and deficits through them in $H$ avoiding $X$. Indeed the selected array and extra sites already return their own cardinality. The highest occupied deficit layer pays for all selected layer sites from the deficit of the same restored selection.

### Two simultaneous trees on the columns

Pay a preliminary deletion $D$ outside the labels for all pivot-column legalities, $e$ chosen pivot-pivot legalities, and all row intersections involving at least one pivot. Allow **arbitrary** remaining intersections among columns. Put
$$
                   d=\max(0,k+|D|+1-e).
$$
There are two forests on the $n$ columns missing at most $d$ edges **in total** from two spanning trees. Every forest edge is assigned a common neighbour outside $D$ of its actual endpoints, distinct across both forests. The same endpoint pair can occur in both with different witnesses.

Indeed partition the columns into $r$ classes and take $X$ to consist of surviving points touching multiple classes. Apply (1) to one column per class after deleting $D\cup X$. This gives
$$
                        |X|+d\ge 2(r-1).
$$
For the assignment, take two disjoint copies of the complete graph on columns. Give every pair the colours of its surviving common neighbours and the same $d$ dummy colours in both copies. For partitions into $r_1,r_2$ classes in the respective copies, take the common refinement on the underlying columns. A point crosses this refinement exactly when it crosses at least one of the two partitions. Since the refinement has at least $\max(r_1,r_2)$ parts, at least $r_1+r_2-2$ colours cross in total (trivial when both partitions are trivial). The [rainbow forest proof](TreeContacts.md) with two components now gives two spanning trees with globally distinct colours. Discard dummy edges. This application requires no compatibility between columns.

## 3. A separation at every width

Take $n\ge6$, $p=n+3$, $t=2n-4$. Use the labels above. Give all labels the same $t$ common neighbours $S$, also adjacent to $\max(0,t-p)$ extra vertices on the label side. For every two labels on the same side of the array (two pivots or two columns) add three private paths of length three between them, with all interiors new and disjoint. Give each interior vertex its own leaf. There are no further edges.

This graph is triangle-free. Write $l$ for the number of leaves. The cap is $l+\max(p,t)$ by the leaf-parent pairs and the complete bipartite part. All labels together with the extra vertices and all leaves attain it, even after deleting $S$. Thus no deficit through any subset of the labels is available after this deletion.

On these labels every positive tree gain requires at least one join on disjoint requests with disjoint rows, hence deletion of all $S$. Its gain is at most $p-1\le t$. Even arbitrary preliminary deletions cannot make the **base** grouped Ramsey gain profitable. For a group of size $a$ split $x+y=a$ its legality costs at least
$$
                 3\left(\binom{x}{2}+\binom{y}{2}\right)
$$
private points. For $a\ge3$ this is at least $\binom a2$ by balancing the two sizes. Also $M(a)-2a\le\binom a2$ since in a triangle-free extremizer a vertex has at most $a$ neighbours and its nonneighbours other than itself have independence at most $a-1$, giving $M(a)\le1+a+M(a-1)$. Private bills for disjoint groups add. Groups of size two gain at most one each, covered together by $t$ whenever any such disjoint-row group is used.

Yet deleting just $S$ makes all pivot-column pairs legal, with $e=0$. The gain $2n-3$ beats the bill by one. This is a control on the designated labels, below maximum order. It does not test every other choice of labels or every further deletion combined with deficit layers.

## 4. Why a fourth full row cannot scale

There is an absolute bound on $n$ for any triangle-free site graph using all $4n$ distinct requests $\{a_i,b_j\}$ on four pivots with the same independent-selection counting rule and no edges between intersecting requests. This restriction concerns the array decoder alone.

Colour each pair of ordered columns $j<h$ by the twelve bits recording whether $(i,j)$ is adjacent to $(i',h)$ for each ordered pair of distinct rows. For sufficiently many columns there are three columns with identical pair colours. Indeed with $r=2^{12}$ colours, successively take a point and keep a largest monochromatic neighbour class in the remaining set. Starting with $(r+1)^{r+2}$ points suffices for $r+1$ steps with a point left. Two chosen points have the same retained colour and form the triangle with that last point.

For each pair of rows at least one direction bit is present on the three columns. Otherwise six independent sites request only five labels. Choose one present direction for each pair. The resulting tournament on four rows has a transitive triple, since some vertex has two outgoing arcs. Assign those rows in transitive order to the increasing three columns. The resulting sites form a triangle, impossible.

Thus three is the largest possible fixed number of complete rows at unbounded width under this decoder. The proof gives no universal supply of the required three pivots in an extremizer. [Checks](cyclic_rows.py) cover independent selections and the separation. The general results are paper proofs.
