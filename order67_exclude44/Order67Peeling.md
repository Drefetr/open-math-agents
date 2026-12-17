# Order 67 with 44 highs · residual neighbourhoods

This continues [Order67Exclude44.md](Order67Exclude44.md) under the same assumptions. Write Q for a minimal noncolourable core on the 23 active lows. Take a vertex v of maximum degree D, its link S and the graph R induced by the other 22−D vertices. Call a vertex removable when its **current** neighbourhood induces an independent set or a spanning star. A star here has no extra isolated vertices. In particular every vertex of degree at most two is removable.

**Computer-assisted conclusions for every such pivot**

* At D=10, R has no removable vertex. Its degrees are 3 through 8. At degree three the neighbourhood contains exactly one edge. The edge count is between 19 and 42.
* At D=9, R cannot undergo two successive removals. Thus at most one vertex is removable, and deleting it leaves minimum degree at least three with no removable vertex. The 35 through 43 edge interval from the rank argument applies to a maximising nine.

These results do not establish h≤43.

## Why the deletion works

Restore vertices in reverse order. With an independent neighbourhood choose no head. With a star point to its centre. Every new triangle then has one red and two blue edges, and every blue edge incident with the new vertex has its other endpoint adjacent to the head. Thus no new possible conflict arises in the head rule of the previous proof. Removability is hereditary under deletion of other vertices, since deleting the centre leaves an independent set. The pivot itself can be left headless. After an exchange it has just one residual neighbour and can still be restored last.

Suppose there are enough removals to leave eleven vertices H in R. By the published orientation census H occurs among the 1,001 exceptions. Each verified conflict clause on H must still be met by an S row projected to H. Use the exact row-cover relaxation of the previous proof with D rows, and its individual position tests. In the full R a row M at u in S of weight k=deg_Q(u)−8 has size 7+k−p, where p is its degree in S. Minimum link degree gives p≥2. The independent-set bound in the link of u leaves at least four positions outside the independent p-set, including v. Thus 3≤|M|≤D−3. Projected rows may be smaller. Only rows of size at least four can cover conflicts.

For i in H put C=N_Q(i)∩S. We will have an edge in C. At ten this follows by enlargement. At nine this follows for the retained bases from a direct verified orientation of every H−i, since moving i to S when C is independent would permit both deletions and a colouring. Whenever u in C meets every edge of C, exchange u and i. The replacement has neighbourhood M minus i, where M includes i. A verified conflict-free orientation of this graph excludes that choice of centre.

For two contacts both endpoints are centres. Each needs a neighbour in N_R(i) by minimum edge codegree two. The two replacement masks have independent intersection disjoint from N_R(i), by K₄-freeness. Consequently an edge ij inside R must have an internal common neighbour, and if it has only one then j belongs to at least one mask. With three contacts there is either a two-edge star or one edge and an isolated vertex. For the star any j adjacent to i and the centre has an internal common neighbour with i, since it cannot see another contact without a K₄. For the single edge both endpoints are centres and must touch N_R(i) with the same intersection restriction. We drop the internal common-neighbour requirement in this case.

## Ten

The base test in twobase.py starts at weight at least d_H−6 and iterates the individual clause costs with neighbouring budgets. In two.cpp add vertex 11 with every removable neighbourhood of size 2 through 8. Smaller degrees were previously excluded. Update the lower weights to at least d_R−6. At a trial degree 8+w the contact count is 8+w−d_R. For two or three contacts apply the centre tests above, raising the degree on failure. These tests are needed only at d_H≥4. Mask weight is at most ten because the owner sees v.

After an exchange, if vertex 11 remains removable, deleting it must leave an eleven-position exception. If its degree is at most one, the first-round list first10.txt applies, since both omitted vertices can then be deleted at degree at most one. Compare only isomorphism invariants, as in the previous proof. Without an edge from the replacement to 11, removability persists by heredity. For other exchanges missing the exception invariant and with 11 no longer removable, try a bounded direct orientation.

Next tenlocal.py uses the link embeddings of leaflink.py from the previous leaf proof, now on the full R. At i embed its residual neighbours as an induced subgraph of a possible full link. The other positions are C. For each u in C choose a row containing i with the prescribed intersection with N_R(i), a possible row signature from the link of u, enough S neighbours and the necessary weight capacity. Adjacent contacts must have independent row intersection. All forced single conflicts through i must be met, and every centre must pass the exchange tests. Failure at the trial degree raises its lower bound. Finally close10.py repeats this with a direct orientation test for every candidate centre, including those passing the signature tests. A cached superset of candidates remains safe as lower weights increase.

| Stage | Count |
|---|---:|
| Eleven-position bases | 569 |
| Labelled removable extensions tested | 121,039 |
| After exchange and weight tests | 274 |
| After local embeddings | 14 |
| After direct centre checks within embeddings | 0 |

## Nine

ninebase.py applies the published K₃,₃,₃ exclusion, degree cap, nine-row cover relaxation and individual costs with projected width at most six. ninefilter.py checks internal neighbourhood signatures against induced subgraphs of admissible links on eight or nine vertices, of maximum link degree four. The signature is the multiset of sorted neighbour-degree lists in the induced graph.

In nine.cpp add y at position 11, then x at 12, to be removed in the opposite order. Both masks on H must be removable neighbourhoods by heredity. Include both choices for xy and check x again in the full graph. For nonadjacent x,y the order is immaterial, so keep one mask ordering. For each of the 13 bases verify the eleven orientations of H−i mentioned above. Each original position therefore has residual degree at most seven. Check all thirteen induced link signatures. At degrees six and seven try centres using direct orientations, including the joint test at seven. A centre meets at most three residual neighbours of i because one common neighbour already lies in C and edge codegree is at most four. No row may add a fifth common neighbour to an internal edge.

ninepost.py and ninepair.py test projected row signatures after deletion of up to two further positions. For an edge ij charge clauses whose alternatives all contain i and j against the remaining codegree budget, using the same minimum-cover computation. Repeat the induced signature check with exact tuples. ninelocal.py uses full row signatures and local embeddings at original positions of degree at least five. The neighbouring limits inherited from the ten case are harmless here since at most eight other neighbours of a row owner have weight at most one each.

| Stage | Count |
|---|---:|
| Bases after cover and degree tests | 153 |
| After induced link test | 13 |
| Mask combinations before full x check | 777,862 |
| After signatures and exchanges | 1,754 |
| After projected row tests | 1,241 |
| After local embeddings | 0 |

## Edge bounds for ten

With 18 edges R is cubic. Every vertex lies in exactly one triangle by the degree-three conclusion. Contract the four disjoint triangles. The remaining edges give a loopless cubic multigraph. In each component choose a cycle, allowing two parallel edges, direct it cyclically, and let every other vertex choose an edge toward this cycle along a shortest path. Thus each triangle selects an outgoing matching edge and no matching edge is selected twice. The selected endpoints in the original triangles are independent. Give just those vertices a head within their own triangle. This covers every triangle without any possible conflict, a contradiction.

For the upper bound let w denote core weight. For X equal to S or R let x_X be the sum of w times internal degree in X and y_X the sum of internal degrees over positive-weight vertices. Define m_X and h_X analogously using degrees in Q−v instead. Sum the neighbouring budgets over each side. With a_X eights on that side this gives

    20 + x_S + m_R − x_R ≤ 110 + a_S
         x_R + m_S − x_S ≤ 132 + a_R.

Every eight sees at least two heavier vertices by the previous proof. Hence also

    10 + y_S + h_R − y_R ≥ 2a_S
         y_R + h_S − y_S ≥ 2a_R.

peelDomain.py enumerates attainable sums ignoring adjacency, with S degrees 2 through 4+w and R degrees 3 through 6+w. This leaves 16,244 numerical ten profiles from 16,654. At 42 edges all ten link vertices are eights, t=20, B=20 and the numbers of core tens are 7, 8, 9 or 10. No graphical completion is asserted.

## Replay and open target

Run in order67_exclude44 in the published tree after the earlier verification. Use Python 3.10+, GNU utilities and GCC C++17 with assertions enabled. The new stages require neither SAT nor nauty.

    bash replayPeel.sh
    bash replayPeel.sh --local
    python3 -B peelDomain.py | diff -u peelDomain.csv -

The first command rebuilds multi-conflict clauses and checks sorted checkpoints. The second replays only the concluding local tests from saved inputs. forced11.txt is the single-conflict output hashed in verify44.sh. peeling.sha256 also binds the checkpoints. Base lines give H code followed by eleven lower weights. Ten extensions insert the mask after the code and give twelve weights. Nine extensions give the code and masks for y and x. Bit j selects position j. H uses bit j(j−1)/2+i for i<j. Thus the full 78 bits are held in separate fields. Neighbour masks fit in 13 bits, and heads.hpp stores triangles dynamically. The nine signature table uses unsigned modular arithmetic with collisions allowed only to admit extra candidates. Every induced subset of every eligible link is checked against the table using the C++ encoder. Direct successes are independently checked against the graph. Exhausting an orientation or local assignment budget retains the possibility. These are computer-assisted graph arguments. The earlier Lean arithmetic coverage is unchanged.

The stages were run in batches and the saved final inputs were replayed together with --local. The complete shell wrapper was assembled from those stages. The published census and previous reductions remain dependencies.

The surviving numerical domain is peelDomain.csv, with the 203 maximising-nine rows unchanged. Impose the neighbourhood restrictions above in addition. The sharp integer target from rank alone at nine remains max e ≤ floor((41b+b²+183)/(2b)) for b nines. For ten it suffices at fixed B and neighbouring weight s to prove e≤21+B/2−s, one below the minimum from t≥10. Neither exclusion is established. A residual census still needs to cover graphs with no available deletion at ten and with at most one at nine.
