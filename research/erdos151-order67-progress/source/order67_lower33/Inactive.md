# The starting triple and highs with seven exterior spokes

Let $I$ be the marked graph on the inactive lows, of order $35-T\le11$. The setup and the selection construction are those of Order67Lower32. The following simultaneous bounds hold.

* If $I$ is four-colourable there is a covering triple of surplus zero. On any triangle-free link of seven positions in $I$ it extends with at most eleven new spoke copies when coverage of the new spokes is optional.
* Otherwise $T=24$. There is a covering triple of surplus at most one. On any triangle-free link of seven positions in $I$ it extends with at most nine new spoke copies when coverage of the new spokes is optional.

These are choices of a single starting triple on the whole of $I$, followed by extensions on any required links. They allow the starting surplus term $116B(T)$ to be replaced by $116[T=24]$.

## Score consequence

Insert the highs of exterior marked degree $j\le6$ first, then the highs with $j=7$. For a high $v$ write $s$ for its number of earlier exterior marked neighbours and $p$ for the added number of spoke copies minus $s$. Keep the monotone envelope $q(7)=5$ from Order67Lower32 for the numerical penalty bound. At $j=7$ we may deduct at least $102$ from that bound whenever $p\le4$, by (4) there.

When $s\le6$ in the last insertion stage, three arbitrary single extensions give $p\le3\lceil s/2\rceil-s\le4$. When $s=7$ and all seven neighbours belong to $I$, the new lemma gives $p\le4$ and even $p\le2$ if $I$ is not four-colourable. In applying the lemma, every edge among the seven neighbours is marked, as witnessed by $v$. Thus the link is exactly the induced graph on these positions in $I$.

Every remaining exception with $j=s=7$ has an earlier high neighbour. Charge one corresponding high-high marked edge to its later endpoint. No edge is charged twice. In particular writing $n_7$ for the number of highs with $j=7$ and $M_{HH}$ for the number of high-high marked edges, the left side of (5) in Order67Lower32 can be reduced by
$$
102(n_7-M_{HH}).
$$
The same argument can use only high-high edges with at least one bare-degree-six endpoint, as $j=7$ requires $b=6$. The reduction can be discarded when negative. If combining this with any other estimate on $q(j)-p$, count a given unit of shortfall only once.

## Finite check

Compile and run `g++ -std=c++17 -O3 Inactive.cpp -o inactive && ./inactive`. The graph generator appends vertices on every independent or triangle-free neighbourhood as appropriate. It discards an isomorphic copy only after finding an adjacency-preserving bijection. In a four-colouring label the vertex colours by the two-bit strings. On an edge select the one index given by the nonzero bitwise exclusive-or of its endpoint colours. Each triangle uses all three indices. For each of 107 triangle-free graphs on seven vertices the checker tests all proper four-colourings up to first-use colour order. Colour permutations only permute the three pair partitions. For each selection enumerate all subsets of the seven spokes that give one or two selected edges in each new triangle. The maximum total of the three minima over 14,090 colourings is eleven.

By the previous order-ten and dense order-eleven tests, a non-four-colourable $K_4$-free graph of order at most eleven has eleven vertices and minimum degree four or five. The lower bound on minimum degree follows by colouring after deletion and extending at degree at most three. Complete such a graph on the same vertices to a maximal $K_4$-free graph. It remains non-four-colourable, so the same degree bounds apply.

Choose a vertex of minimum degree $d$, its triangle-free neighbourhood $X$, and the remaining $10-d$ vertices $Y$ inducing a $K_4$-free graph. Enumerate both parts up to isomorphism, then all choices of the $Y$-to-$X$ neighbourhoods. Each such neighbourhood contains an edge, since the corresponding nonedge to the root must form a four-clique when added. Prune only for failure of this condition, the minimum degree or $K_4$-freeness. At completion check maximality by requiring an edge in the common neighbourhood of every nonadjacent pair. Test proper four-colourability by trying all classes in order of first use.

| Minimum degree | Completions | Maximal | Non-four-colourable |
|---:|---:|---:|---:|
| 4 | 179,192 | 2,235 | 128 |
| 5 | 312,225 | 11,376 | 290 |

The last column reduces to eleven distinct graphs. Close this list under deleting an edge while retaining non-four-colourability, always testing isomorphism before discarding a graph. Every target graph is reached because all supergraphs along a reverse completion sequence are non-four-colourable. This gives 56 graphs.

Each graph comes with a string of nonzero three-bit masks in lexicographic order of its edges. The checker verifies coverage and surplus at most one. On every triangle the bitwise union is seven and intersection is zero. For the 407 induced triangle-free subsets of order seven it checks the same three minima as above, with worst sum nine.

Two further facts are checked for each non-four-colourable graph. It has between 29 and 32 marked edges and every nonedge has a common neighbour, precluding any bare edge within $I$. For any outside vertex with $u$ bare and $v$ marked neighbours in $I$ we have $2u+v\le8$. Indeed the bare set is independent and has no marked edges to the marked set. The latter induces a triangle-free graph. The checker enumerates all such pairs of sets.
