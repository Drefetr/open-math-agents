# Simultaneous extension across adjacent light vertices

Let Q be an edge-minimal K₄-free graph having no red/blue edge colouring avoiding monochromatic triangles. Discard isolated vertices. Assume order 30 and maximum degree at most 13. Write M for the number of edges. Call degree-eight vertices light.

| M at most | Induced graph on the lights |
|---|---|
| 131 | Independent |
| 132 | Matching and isolated vertices |
| 133 | Triangle-free with maximum degree two |

There are extra restrictions below on degree-nine common neighbours. These are individual witness results. They use no reduced host budget beyond the displayed hypotheses. The [H37 exclusion](../../by_high/H37/README.md) uses a separate route. Both proofs are computer-assisted outside Lean.

## Two links on the same remainder

Use the [light triangle exclusion](../triangle_extension/README.md). Suppose x,y are adjacent lights and put F=Q−{x,y}. Their p common neighbours are independent by K₄-freeness and heavy by the triangle exclusion. By [Rank](../round4/Rank.md) and minimum codegree, p is two or three. Let the private positions on a side be the neighbours of its centre other than the other centre and the p common neighbours.

Freeze a good colouring of F, which exists by minimality. At x keep every assignment of colours to its seven exterior spokes avoiding monochromatic triangles with both other vertices in F. Project these assignments onto the p common positions. Do the same at y in the same common order. Each projected family is nonempty, also checked for every link word. Any two choices lift independently. The edge xy can receive colour i precisely when the two choices never agree on i at the same position. Therefore **every pair of projected strings must agree somewhere on zero and somewhere on one**.

Pair.py takes all seven eight-links from TenPrice via Seeds, distinguishes the other centre and permutes its neighbours in every order. Private labels are immaterial. For each side it groups all exterior edge words by their exact projected families, dropping only families that cannot be blocked even by a single opposite string. It pairs families by the universal test above. For each fixed pair of oriented links it keeps on each side all words with some blocking partner. A selected path consists of two incident edges opposite in every retained word on that side. These are induced paths by triangle-freeness of the link. Hence prescribing both edges blue fails in F for every selected path.

| p | Oriented sides | Ordered pairs | Pairs allowing blocking | Of these, nonempty intersection of all selected paths |
|---|---:|---:|---:|---:|
| 2 | 44 | 1936 | 1936 | 0 |
| 3 | 168 | 28224 | 10560 | 1728 |

Every blocking pair has a selected path. The intersection over all selected path vertex sets on both sides contains at most one vertex, always a common position if present. All tests keep the same link pair throughout. They do not require a path on each side.

## How many vertices can a failed prescription omit?

Use the [triangle proof](../triangle_extension/README.md#cost-of-omitting-vertices) from the choice of a smallest induced failure through its path price, with F as above. Each selected path has a common deleted corner. Choose a smallest induced failure in F containing the path and minimise its edges retaining the path. Call the result K, its omitted set in Q O, and put k=|O|. The order-19 argument there gives 2≤k≤10. Off-path vertices in K have strong links, in particular degree at least eight. Put

    R = e_Q(O) − Σ_{v in O}(d_Q(v)−8)
    s_i = 8 − d_{Q−O}(i)

for path positions i. Since every vertex of F has degree at least seven, s_i≤k−1. For caps c on these three values the necessary inequality is

    0 ≤ 1524(2M−240−8k+2R) + best(c) − 760(27−k) − 312.

Here best is imported directly from the triangle checker. It also caps each s_i at eight minus its degree in K. A zero cap uses the stronger eight-link estimate there and is used only for a vertex known to have a strong link in Q−O.

For k=5 through 9 use the [drop bounds](../../by_high/H36/Small.md) on 8k−2R, giving R≤7,10,14,18,22 respectively. For k=10 we strengthen the drop to 28. Apply the [eleven-set charges](../../by_high/H36/Drop11.md) on ten vertices, replacing 11 by 10 in the fourth charge. The same double counts apply. Use its seed columns, now excluding a positive LL edge count in a light centre's restricted link by the triangle exclusion. With h=0 through 6 heavy vertices, the integer vectors in Pair.py give 100000 times 2R at most 5306672, so R≤26. For h≥7 use Turán's 33 edges minus h. At M=133 the six gaps for k=5 through 10 are −868, −3156, −2396, −1636, −876, −116.

For k=4 write O={x,y,z,w}. Then R≤4 by Mantel for four lights or Turán with at least one heavy. If all three s_i equal three, all three path vertices see both z and w. Thus zw is absent by K₄-freeness. Each of z,w contributes at most one edge to {x,y} after subtracting its excess, giving R≤3. In that case even caps (3,3,3) fail since increasing one cap by one adds at most 1524 while losing one unit of R costs 3048. Otherwise caps (3,3,2) in any order give gap at most −736.

For k=3 write O={x,y,z}. Then R≤2, with equality precisely when z has degree seven in F. At M=132 the gap is at most −488. At 133 edges R≤1 also gives at most −488, and caps (1,1,1) at R=2 give −320. Thus a third omission requires M=133, a degree-seven z in F and a path vertex adjacent to z of degree seven in F.

## Simultaneous consequences

At M≤132 every failure spans F. Each vertex missed by some path therefore has a strong link in F, by taking the failure for that path and adding back edges. The intersection result leaves at most one exception, a common position when p=3. In particular no private position can be light, proving the matching assertion. At M≤131 take any selected path. With k=2, R=1 and caps (1,0,0) in any order the gap is at most −424. This excludes xy.

At 133 edges let S be the vertices of degree seven in F. They are exactly the private lights and common nines. For every selected path T, at most one member of S lies outside T. If one does, it is the third omission and must see a member of S on T. Enumerate S by taking a subset of the first path and at most one further position. Forbid adjacent private lights on a single side. Test the preceding condition on every path, allowing every cross-side private edge and using actual link edges elsewhere. The possible nonempty multisets of position types are

| p | Types, with C common and L,R private on the two sides |
|---|---|
| 2 | LR |
| 3 | C, CL, CR, LR, CLR |

Thus each end of every light edge has at most one other light neighbour. In the LR case the two private lights must be adjacent since some path misses one of them. This forces a light four-cycle in that case.

## Verification and relation to H37

Run `python3 -B Pair.py` here with Python 3.10+ and g++ supporting C++17. Compare stdout with Results.txt. An optional first argument supplies the historical seeds checked against the pinned digest. The arithmetic is integral. The last audit of masks is independent of the structural proof.

At revision cd5c6221a9749dd125c46587ccee50c2b065a12f the [H37 replay](../../by_high/H37/replay.sh) passed with the pinned link inputs. Pair.py additionally matches each Transfer mask to a unique overlapping removal of exactly that mask, retaining all holes. U counts union edges and I induced edges. Grouping by U gives the following reconciliation.

| U | Records | Record/X pairs | Certificates |
|---|---:|---:|---|
| 131 | 14 | 112 | Floor132 |
| 132 | 7 | 40 | Mixed 2, Pure 27, Saturated 11 pairs |
| 133 | 2 | 10 | Pure |

The complete exclusion uses those certificates and their imported hypotheses. The adjacent-light bounds alone do not exclude arbitrary witnesses at 132 or 133 edges. The resulting lower bound of 38 applies to the reduced noncolourable count only.
