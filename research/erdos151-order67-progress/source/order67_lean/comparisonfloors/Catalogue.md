# Restricted coverage and a catalogue-free reduction at 48 vertices

Paths refer to research tip `2746c6e9dcff5eba1873382b86a20ce4f1bf4e73`. The graph arguments below are mathematical proofs. The Python checks certify the arithmetic and the pinned finite replay outside Lean. None of these is an imported Lean assumption.

## A direct route at 48 vertices

**Claim.** A triangle-free graph on 48 vertices with 179 edges and independence number at most 11 has only degrees seven and eight. The separate continuation in [Structure.md](Structure.md) treats this last case. This argument uses the cap-ten scalar row, with no refinements at orders 37–39 and no catalogue coverage.

Write $D(v)$ for the sum of the degrees of the neighbours of $v$. Use the closed-neighbourhood inequality of `order67_lower/Order67LowerFloors.md`. At degree $d$, put
$$
 B_d=179-T_{10}(47-d),\quad
 \gamma(v)=B_d-D(v),\quad
 C_d=d^2+T_{10}(47-d)-4d-149.
$$
The sum of the nonnegative $C_d+\gamma(v)$ is eight. The only affordable degrees are

| Degree | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Charge | 5 | 1 | 0 | 0 | 5 |
| Upper bound on $D$ | 30 | 41 | 51 | 62 | 70 |

A five would be unique and leave room for at most three sixes, giving $D\ge 3\cdot6+2\cdot7>30$. Let $f$ and $h$ count sixes and nines. There are $22+f-2h$ eights. Write $R$ for the eights with $\gamma=0$, called tight here, and $U$ for the remaining eights. Thus
$$
 h\le1,\quad |U|\le 8-f-5h,\quad t=|R|\ge14+2f+3h.
$$

Deleting the closed neighbourhood of any $x\in R$ gives order 39, size 117 and cap ten. At this boundary the charge with $(a,c)=(2,105)$ has zero budget, leaving degrees five and six with mean six. So every residual degree is six. For every nonadjacent $v\ne x$,
$$
 |N(v)\cap N(x)|=d(v)-6.
$$
Let $r(v)=|N(v)\cap R|$. If $r(v)=0$ and $v\notin R$, counting walks of length two into $R$ gives
$$
 \sum_{w\sim v} r(w)=(d(v)-6)t. \tag{1}
$$

### Excluding sixes

Each six has a six-neighbour since $6\cdot7>41$. No vertex adjacent to a six can have a tight neighbour. Otherwise that six and the tight neighbour would share a neighbour, impossible by triangle-freeness for an adjacent pair and by the codegree formula for a nonadjacent pair. In particular a six itself has no tight neighbour. The upper bounds on $r$ at degrees six through nine are $0,2,6,7$ respectively, by using zero for vertices seeing a six and the $D$ limits with minimum neighbour degree seven elsewhere.

Suppose $f\ge2$.

* A nine adjacent to a six would have $3t\ge63$ in (1), but the eight other neighbours contribute at most 56.
* An eight adjacent to a six belongs to $U$ and has $D\le61$. If $f=2$, a six seeing this eight would have $D\ge6+4\cdot7+8=42$. Otherwise $2t\ge40$. With two or more six-neighbours, the eight's sum in (1) is at most $6\cdot6+1=37$ as there is at most one nine. With exactly one, the remaining seven neighbours have degree sum at most 55. Their total contribution is bounded by $7\cdot2+4(55-7\cdot7)=38$ since $r(w)\le 2+4(d(w)-7)$ there. Both contradict (1).

Hence every external neighbour of the sixes is a seven. For any such seven let $b,c,j$ count neighbours of degrees six, eight and nine. We have $1\le b\le f-1$ because the sixes contain an edge. Its eight-neighbours are all in $U$. An eight in $U$ has at most five tight neighbours by $D\le61$ when it sees no six. Consequently
$$
 b+c+j\le7,\quad c\le 8-f-5h,\quad j\le h,\quad
 c+2j\le2+b,\quad 14+2f+3h\le t\le14-2b+3c+5j.
$$
The last bound uses (1). The complete list of admissible rows $(f,h;b,c,j)$ is
$$
 (2,0;1,2,0),\ (2,0;1,3,0),\ (3,0;1,3,0),\ (3,0;2,4,0),\ (4,0;2,4,0).
$$
There is at least one such seven. Indeed $f\le8$, and the triangle-free subgraph on the sixes sends at least $6f-2\lfloor f^2/4\rfloor$ edges outside by Mantel's inequality. In every row $h=0$ and $c\ge2b$. Thus there are at least $2(6f-\lfloor f^2/2\rfloor)$ edges between sevens and $U$. But each vertex in $U$ sends exactly $2+\gamma(v)$ such edges, so there are at most $3(8-f)$, a contradiction.

### Excluding the nine

Suppose $f=0,h=1$. There are 20 eights and at least 17 tight eights. The nine $z$ sees at most seven eights. Every tight eight $x$ nonadjacent to $z$ has six eight-neighbours and two seven-neighbours. Exactly three of the six see $z$, by the codegree formula and because a seven cannot see both an eight and a nine.

Each of the 13 eights outside $N[x]$ sees exactly two vertices of $N(x)$. The three eight-neighbours seeing $z$ can each send at most three edges there, the other three at most five, and the sevens at most one. The total capacity $3\cdot3+3\cdot5+2=26$ is attained. All six eight-neighbours are tight, by equality in their $D$ bounds. If $q$ and $r$ count tight eights respectively nonadjacent and adjacent to $z$, then $3q\le4r$ as a tight eight seeing $z$ sees only four eights. But $q\ge10,r\le7$. This proves the claim.

## What coverage the historical proof needs

Use the paper's index $k=s+1$ in [Goedgebeur and Radziszowski, 2013](https://doi.org/10.37236/2824). Theorem 2 supplies the elementary small-order floor. Table 5 supplies cap-nine floors and the order-42 exclusion. Table 15 is an **additional** class-count input. The historical extension only needs upper bounds on the class counts, given the verified lists.

A target residual is triangle-free, has independence at most nine and has order and size $(31,73)$ or $(32,81)$. Table 5 gives the following restrictions.

* Each target residual is edge-critical for the independence cap. Deleting an edge leaves a triangle-free graph with too few edges. Its independence number is nine, since otherwise one could add an isolate and contradict the next floor.
* Its maximum degree is at most seven or eight respectively by deleting one vertex and using the preceding floor. It has no isolated vertex, since deleting that vertex and adding a disjoint edge would contradict the next floor. If $v$ has degree one and its neighbour $w$ has another neighbour $u$, a ten-set independent after removing $wu$ must use both endpoints, and replacing $w$ by $v$ contradicts the cap. This leaves a possible isolated edge unless further bounds are used.

The actual minimum and maximum degree pairs in the stored lists are as follows.

| Order, size | Degree range | Representatives |
| --- | --- | ---: |
| 31, 73 | 3–5 | 42 |
| 31, 73 | 3–6 | 1,708 |
| 31, 73 | 4–6 | 907 |
| 32, 81 | 4–6 | 3,092 |
| 32, 81 | 4–7 | 3,500 |

These observed ranges cannot be imposed on an unknown residual merely from checking the files. For example, a missing class with maximum degree eight at order 32 is compatible with the one-vertex deletion bound. Restriction to maximum degree six at order 32 suffices for the **117-edge** argument, because its parent is six-regular. The 118-edge and mixed overlap arguments have no such regularity premise.

### Weaker sufficient coverage by roots

Call a root covered when deleting its closed neighbourhood gives a graph isomorphic to a listed representative. The following are separate sufficient statements about **possible parent graphs** with cap ten. They require no global classification of unrelated residuals. They are open mathematical inputs, even with the observed census.

* At order 39 with 117 edges, at least nine roots are covered. In fact the only property required of those nine residuals is minimum degree at least four and at least 28 vertices occurring in pairs of codegree at least three. The new endpoint check among the 3,092 representatives of maximum degree at most six yields 69, 1,028 and 1,995 graphs with respectively 28, 30 and 32 such vertices. Each endpoint has an uncovered residual since its partner has degree at most three there. More generally the endpoint fails the minimum-degree test. If $g$ roots pass both tests, each has at most four other passing roots nonadjacent to it. The passing vertices induce minimum degree at least $g-5$. Every nonadjacent pair there has at most two common neighbours by the same deletion argument. Counting non-returning two-step walks from a vertex gives $(g-5)(g-6)\le 2(g-1-(g-5))$, impossible for $g\ge9$.
* At order 37 with 100 edges, one nonadjacent pair of covered tight fives suffices. At order 39 with 118 edges, one nonadjacent pair of covered tight sixes suffices. Three covered tight roots of the indicated type guarantee such a pair by triangle-freeness.
* At order 38 with 109 edges, one nonadjacent pair of covered tight fives suffices. Otherwise one nonadjacent pair of covered tight sixes with common-neighbour count different from two, or a covered tight six with three distinct other covered tight sixes nonadjacent to it, suffices. Six covered tight sixes guarantee one of these conditions. Indeed, in the absence of either condition, those six induce minimum degree at least three and hence the complete bipartite graph with parts of size three, contradicting the restriction to two common neighbours.

Here “tight” on orders 37–39 uses the deficiency relative to cap nine in `order67_lower/Order67LowerOverlap.md`. That file proves the existence of eight tight roots of the tested types in total for each of the three overlap cases. Thus complete coverage implies these narrower alternatives, including at order 38 where either three fives or six sixes exist. The alternatives describe exactly the patterns refuted by the historical overlap conclusions. No absolute minimality among all conceivable proofs is asserted.

## Replay and feasibility

Run `python3 -B order67_lean/comparisonfloors/Catalogue.py` for the new arithmetic and census. Append `--overlap` for the full historical proof replay with assertions on and byte-for-byte comparison with the pinned log. The wrapper checks digests before importing sources. The original replay checks both graph6 files, including the independence cap by include/exclude search and inequivalence by isomorphism-invariant colour histories with rooting for unresolved groups. Equal signatures would require further testing. Their separation provides a **lower bound** on the class counts. The upper bounds 2,657 and 6,592 are the external part of Table 15.

The historical C++ test matches the two labelled intersections by actual adjacency-preserving bijections. A colour collision only adds candidates. The two sides are disjoint even for the same input representative. The edge balance after matching is $m-2E+e(Q)-2w$ with $E$ residual edges and $w$ common neighbours. Both positions are recorded in each successful match. The bound $w\le3$ in the code is consistent with the **listed** minima and the tested degrees. It is unsafe to apply it to unseen classes without a separate argument.

| Parent order, degree | Matched bijections | Surviving cross assignments | Most positions per graph |
| --- | ---: | ---: | ---: |
| 37, 5 | 3,941,091 | 0 | 0 |
| 38, 5 | 7,812,730 | 0 | 0 |
| 38, 6 | 6,726,399 | 58, all with two common neighbours | 2 |
| 39, 6 | 13,575,382 | 0 | 0 |

The bundled replay took 196.18 seconds elapsed and 190.60 seconds user CPU on this worker, including representative checks, compilation and 32,055,602 matched bijections. This measures checking supplied lists. A fresh labelled search starts from $\binom{465}{73}$ or $\binom{496}{81}$ edge sets before pruning, about $3.03\cdot10^{86}$ and $3.69\cdot10^{94}$ respectively. Even dividing these counts by the full vertex permutation group sizes leaves more than $10^{52}$ and $10^{59}$ orbits of unrestricted graphs with the specified size. The replay gives no estimate for the speed of exhaustive isomorph-free generation and no Lean proof of coverage. I did not start an unbounded generation run. The local reduction above examines only degree triples and neighbour-degree multisets of length at most nine.
