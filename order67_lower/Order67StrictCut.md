# A stronger excess drop when two or more vertices leave the live set

Use the definitions and hypotheses of [LiveDeletion.md](LiveDeletion.md). The marked graph always uses the original labels. Suppose \(B\) is the current live set, \(t=|B|\le38\), and deleting \(x\in B\) leaves a nonempty live set \(B'\). Write \(J\) for the original marked graph induced on \(B\), and put
\[
 C=B\setminus B',\quad c=|C|,\quad q(v)=d_J(v)-8,\quad
 s=\sum_{v\in C}q(v),\quad p=|E_J(C,B')|.
\]
The decrease \(\Delta\) in internal excess is exactly \(s+p\). It is even, and \(c\le17\) since \(|B'|\ge21\).

**Claim.** If \(c=2\), then \(\Delta\ge14+2s\). If \(c\ge3\), then \(\Delta\ge16\). No extra assumption on \(q(x)\) is needed for the latter conclusion.

## 1. Strict cuts of a critical graph

Let \(Q\) be an edge-minimal obstruction to a good two-colouring of the marked edges. Its maximum degree is at most thirteen. Consider a partition of its positive-degree vertices into two shores of at least two vertices each. Write \(P\) for the number of crossing edges. Then

* \(P\ge11\).
* If \(P=11\), some endpoint has at least six neighbours across the cut.

Here is a proof with a finite check. We have \(P\ge8\) by **Critical.cut_eight** in Order67G11CoreCut.lean. Moving a vertex with \(k\) crossing neighbours across the cut gives another nontrivial cut, so \(8\le P+13-2k\). Thus if \(8\le P\le10\) we can restrict \(k\le\lfloor(P+5)/2\rfloor\). For \(P=11\) we test only cuts with \(k\le5\) everywhere.

Colour the two shores separately, which is possible by minimality. A triangle using both shores has two crossing edges. Join those edges in a conflict graph and label their conflict by the third, internal edge. The conflict graph is triangle-free by the argument of **cut_free** in Order67G11CoreCut.lean. In fact three pairwise incident crossing edges must share an endpoint, and three pairwise conflicts there would require a \(K_4\). Each crossing edge belongs to at least two triangles in \(Q\), by the critical-edge property, so the conflict graph has minimum degree at least two.

Consider the bipartite graph of crossing edges alone, ignoring isolated vertices. Each of its components contains at least four edges, since its edges are a union of conflict components, each triangle-free of minimum degree two. If there is more than one component, each consequently contains at most seven crossing edges. The seven-vertex link extension theorem used in **cut_spokes** applies separately in each component with the internal colours fixed. So the crossing graph may be assumed connected.

### Finite extension test

[Order67StrictCut.cpp](Order67StrictCut.cpp) checks the following stronger condition for every remaining case. Every assignment of colours to the internal edges relevant to conflicts extends to the crossing edges after possibly complementing either or both entire shore colourings. Such complements preserve the good colourings on the shores.

1. Let \(n\le m\) be the numbers of nonisolated endpoints on the two shores. Connectivity gives \(n+m\le P+1\). The degree cutoff is strictly below \(P\), so \(n\ge2\). Use rows for the first shore and columns for the second. Order rows by nonincreasing degree, then order columns by bitmask. Column permutations preserve the row degrees. The checker generates all nonempty column masks in nondecreasing order, allowing repetitions, using \(P\) ones in total and the required degree cutoff. It checks connectivity by propagation on the rows, and rejects an occupied cell whose row and column degree sum is below four, since that edge could not belong to two triangles.
2. An internal edge can affect the extension only if its endpoints have a common opposite neighbour. Branch on including or excluding each such pair. An inclusion is suppressed if it completes a triangle on one shore with a common opposite neighbour, or a pair of adjacent vertices on each shore with all four crossing edges. Both configurations are \(K_4\)'s. Every inclusion adds the associated conflicts at all common opposite neighbours. Test only final conflict graphs of minimum degree at least two.
3. Give each included internal edge a distinct bit. Try crossing colourings \(X\) with the last colour zero. Global complementation gives the opposite choice. When two crossing edges in a conflict have identical colour, the associated internal bit must have the opposite colour. A bit forced both ways excludes this \(X\). With at most one forced bit per shore, any initial assignment works after choosing the two complements. Otherwise list every assignment satisfying the forced bits, varying all unforced bits. Mark each listed assignment and its three images under complementing the shores. Coverage of all assignments proves extension. The checker asserts complete coverage in every case.

| \(P\) | Generated matrices | After incidence tests | Extension tests |
|---:|---:|---:|---:|
| 8 | 1,954 | 49 | 204 |
| 9 | 20,266 | 161 | 4,623 |
| 10 | 74,973 | 506 | 124,010 |
| 11, maximum crossing degree five | 879,001 | 1,793 | 18,359 |

Every test succeeds. The resulting good colouring of \(Q\) would contradict criticality. This proves both strict cut statements.

## 2. Edges among lost vertices of internal degree eight

Call a vertex **light** here if \(q=0\). Let \(a\) count the vertices of \(C\) with positive \(q\), and put \(r=c-a\). Let \(F\) be the subgraph of \(J\) induced by the \(r\) lost light vertices.

At \(v\in V(F)\), let \(d\) count its neighbours in \(F\) and \(u\) the triangles of \(F\) containing it. Take any critical graph witnessing \(v\) in the current live set. It is a subgraph of \(J\), and the critical minimum degree eight forces all eight incident edges at \(v\) to occur in this witness. Every light neighbour in turn has all its incident edges present. The eight-link at \(v\) thus contains the selected \(d\) light neighbours, inducing exactly \(u\) edges. These edges form a matching by **Critical.no_all_light_diamond**. Each selected neighbour has link degree at most three by the exclusion of codegree four between two adjacent degree-eight vertices of a critical graph in **Eight.lowcap** of Order67G11CoreEightTransfer.lean and the maximum degree four in a critical eight-link.

The supplied **Eight.cover8** enumerates the seven possible eight-links up to isomorphism. [Order67StrictCut.py](Order67StrictCut.py) checks its seven codes against Order67G11CoreEightData.lean and considers every subset satisfying the preceding matching and degree restrictions. It verifies
\[
 d\le6,\qquad \max(0,d-4)\le u\le\min(2,\lfloor d/2\rfloor).
\]
When \(d=6\), **both unselected neighbours have link degree four**.

For any triangle of \(F\), the sum of its three degrees in \(F\) is at most \(r+3\). Each of the other \(r-3\) vertices sees at most one triangle vertex by the all-light diamond exclusion. Summing over triangles gives
\[
                  \sum_{v\in V(F)} u_v(3d_v-r-3)\le0.
\]
Consequently for any integer \(b\ge0\),
\[
  2000|E(F)|\le r\max_{d,u}\big[1000d-bu(3d-r-3)\big].
\]
The maximum uses the checked pairs. Taking the smallest resulting integer upper bound for \(b=0,\ldots,1000\) gives the following caps \(L(r)\).

| \(r\) | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(L(r)\) | 16 | 18 | 22 | 26 | 30 | 34 | 39 | 45 | 48 | 51 |

## 3. Applying the bounds

By summing the degrees in \(C\),
\[
                   \Delta=8c+2s-2|E(J[C])|.
\]
This proves the \(c=2\) assertion. For \(3\le c\le10\), the \(K_4\)-free Turán bound \(|E(J[C])|\le\lfloor c^2/3\rfloor\) suffices except at \(c=10,s=0\), when the light degree bound gives at most \(3c\) edges.

Now \(11\le c\le17\). Suppose \(\Delta\le14\). Choose a lost vertex \(y\ne x\). Every current critical witness \(Q\) for \(y\) contains \(x\) in its active support, as otherwise \(y\) would remain live after deleting \(x\). Both \(x\) and \(y\) lie on the lost shore. The other shore contains at least \(21-c\ge4\) active vertices of \(Q\). The crossing edges of \(Q\) form a subset of those counted by \(p\). Thus \(p\ge11\) by §1 and \(s\le3\).

In fact \(p\ge12\). If \(p=11\), then the cut in \(Q\) also has size eleven. Exactly two lost vertices of \(Q\) would already require at least \(2\cdot8-2=14\) crossing edges. Otherwise moving any lost endpoint \(v\) across leaves two or more vertices on each shore, so its new cut size is at least eleven. Hence \(2k\le d_Q(v)\le8+s\le11\), giving at most five crossing neighbours. Every surviving endpoint has at least eight neighbours in \(J[B']\), since it is still live, so it too has at most five crossing neighbours in \(J\). This contradicts the second strict cut statement.

We now have \(a\le s\le2\). The sum of the \(J\)-degrees of the \(a\) positive-excess lost vertices is \(8a+s\). Summing the degrees of the lost lights therefore gives
\[
              8r\le 2L(r)+8a+s+p,\qquad
              \Delta\ge8r-2L(r)-8a .
\]
The table leaves only \((c,s,a,r,p)=(17,2,2,15,12)\), necessarily with equality. Thus every lost light vertex has six neighbours in \(F\). Both positive-excess lost vertices have degree nine and all nine of their neighbours are lost lights, since equality uses every one of their incidences at a lost light.

Take one such degree-nine vertex \(v\), and any of its neighbours \(w\). The critical witness for \(w\) contains all eight edges at \(w\). Since six neighbours are selected lost lights, §2 gives codegree four between \(w\) and \(v\) in the witness. The critical degree of \(v\) is therefore at least nine by the exclusion of codegree four between adjacent degree-eight vertices. It is at most nine in \(J\), so **both endpoints are saturated in the same witness**. Hence the codegree is exactly four in \(J\) as well. This works separately for each \(w\).

The link of \(v\) in \(J\) would be a triangle-free 4-regular graph on nine vertices. It cannot be bipartite since its parts would have equal size. A shortest odd cycle has length \(g\ge5\), is chordless and each outside vertex has at most two neighbours on it. Indeed, three or more neighbours give gaps of length at least two and some odd gap of length at most \(g-4\), yielding a shorter odd cycle. Counting incidences gives \(4g\le2g+2(9-g)=18\), impossible. This eliminates the equality case and proves the claim.

The [Lean drop check](../Order67G11LowerDrop.lean) verifies the link subsets and sufficient numerical estimates using a single multiplier on triangle incidences. The [odd-link lemma](../Order67G11LowerOddLink.lean) rules out the last regular graph by counting disjoint neighbourhoods. The crossing enumeration and its use for critical graphs are external to these lemmas.

## Replay

Run `python3 -B Order67StrictCut.py` beside the other lower-frontier scripts with a C++17 compiler named `g++`. This replays the crossing tests, seven-link subset tests, light edge caps and finite arithmetic. The proof combines these checks with the stated graph arguments and the supplied critical-graph results.
