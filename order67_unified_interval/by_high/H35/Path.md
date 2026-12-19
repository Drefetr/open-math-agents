# Path32 · An individual order-32 witness needs at least 139 edges

Let Q be a K₄-free edge-minimal obstruction to a red/blue edge colouring avoiding monochromatic triangles. Discard isolates. Assume maximum degree at most 13 and order 32. Then its excess F = 2|E(Q)| − 8·32 is at least **22**. The proof is computer-assisted, outside Lean, and uses the historical link, extension and rank inputs of [PathRank](../../simultaneous_selection/round5/PathRank.md). No diameter, saturation or signing assumption enters this individual result.

Run `python3 -B Path.py` in this directory with assertions enabled, Python 3.11+ and a C++17 compiler. The checker regenerates [Seeds](../../critical_transfer/round3/Seeds.py) in temporary storage. An optional argument supplies that generated file, checked against the same SHA-256. The prices were discovered by linear optimisation. All exclusions are checked by integer arithmetic.

## An eleven-vertex deletion

In Q call a vertex light at degree eight and heavy otherwise. Every vertex has degree at least eight by the critical link cut bound. For T of size r define the excess drop on taking the induced complement by

    Δ(T) = 8r + 2 Σ_T (d−8) − 2|E(Q[T])|.

We claim Δ(T) ≥ 24 at r = 11. Write f,t for the numbers of lights and heavies in T. For each vertex in T use L,H as the indicators of those classes, d as its degree in Q, l,h as the neighbour counts within T in the two classes, and a,b,c as the LL, HH and mixed edge counts in its link restricted to those neighbours. These letters are local to this calculation.

For d = 8,9 and k = l+h ≥ 5 test every subset of every seed link **before** imposing any prescribed path restriction. This avoids circularity. For k ≤ 4 and for every larger degree test the following relaxation with 0 ≤ k ≤ min(d,10). All counts are nonnegative integers.

* The link is triangle-free, so 4a ≤ l², 4b ≤ h², 4(a+b+c) ≤ k², and c ≤ lh.
* A light link position has degree at most four and at most three if the centre is light. At a light centre the light positions induce maximum degree one. These are the critical eight-link, two-star and diamond inputs of [Deletion](../../active_contacts/Deletion.md). Hence 2a+c ≤ (4−L)l and, at a light centre, 2a ≤ l.
* Every link position has degree at most d−4, giving 2b+c ≤ (d−4)h. Indeed its neighbours are independent, and an independent set of size d−3 would leave three positions. At most one edge there gives a cut with at most one uncut edge. If they form a path, its bipartition extends since an independent position cannot see both sides of the path.

In all cases l ≤ f−L and h ≤ t−H. The first five coordinates in the verifier have sums f,t,0,0,0. The third counts mixed edges from both ends with opposite signs. The fourth and fifth count triangles with two lights and with two heavies respectively. Each such triangle is counted once at each of the two like ends and twice with the opposite sign at the remaining end.

The next six coordinates have sums at most zero. For each of the three edge classes LL, HH, LH, sum the following inequality over its edges xy, once for each target class C of size s. Count neighbours only in T.

    deg_C(x)+deg_C(y) − s − |N_C(x) ∩ N_C(y)| ≤ 0.

This follows by taking the union of the neighbourhoods. For example the LL edge sum with heavy targets has twice its value equal to Σ L(2lh−tl−c). For mixed edges with light targets the unscaled sum is Σ [L(lh−fh−c)+Hl²]. The other four use the same counts. These sums couple the two endpoint neighbourhoods in the same eleven-set.

At each t the final six prices are nonpositive. Every column has priced value at most 10000(2d−8−l−h). Summing gives 10000Δ(T) at least the first two prices times f,t respectively, added together. The smallest lower numerator is **223350**, at t = 2. Evenness yields Δ(T) ≥ 24.

At r = 12 if T contains a vertex v with at least three neighbours outside T, then

    Δ(T) = Δ(T minus v) + 2d(v) − 8 − 2deg_T(v) ≥ 24 − 2 = 22.

This condition on the twelfth position is essential to the argument.

## Transfer by a failed prescription

Suppose F ≤ 20. By the local slack bound at thirteen in [No13](../../simultaneous_selection/transition/No13.md), each thirteen costs at least 2596. Only its local estimate is used. The mixed prices and triangle rank give total slack at most 1524F−760·32 ≤ 6160, so at most two thirteens occur.

At a degree-eight or degree-nine centre v, each listed seed path X on three positions fails the prescription that both edges be red in a good colouring of Q−v. Take an edge-minimal failure retaining those two edges and their endpoints. Let T be all omitted vertices, including v, and put r = |T|. If a light neighbour of v lies outside X, it too must be omitted. Otherwise it would have degree at most seven in the failure, contradicting unprescribed restoration. Thus r ≥ 2.

The proof of the order bound in [PathRank](../../simultaneous_selection/round5/PathRank.md) applies through the [order-19 test](../../critical_transfer/round3/Path19.md). Specifically, in an order-19 failure the three path degrees sum to at most 12+12+11 since they lost v. At most 31 incidences can reach the sixteen other vertices. If all sixteen had degree eight, each would need at least two path neighbours by the free-star diamond and eight-link bounds. Thus there is a pivot of degree at least nine and the nine-position test applies. Orders below 19 are excluded by the preceding pivot tests of PathRank. Hence r ≤ 12.

Use the free-edge rank and path gain estimate of PathRank, with its actual n = 32 and F ≤ 20. The estimate is proved there before substituting the old order and excess range. It uses only the prescribed failure, its unrestricted colouring by criticality, local free-star tests and degree caps. For each x in X let i be its path degree and K its degree in Q−T. Then max(8−r,6−i) ≤ K ≤ 12 and

    1524Δ(T) ≤ 1524·20 − 760(32−r)
                + Σ_X [760 + gain(K,i) + 1524(8−K)].

The checker regenerates the gain table. At r = 2, if both omitted vertices are light, at most one K can be six by the diamond bound on their edge. Otherwise Δ is at least 16. For r = 3 through 10 import the individual drop bounds from Deletion. At r = 12, v sees all three path positions outside T, so the new twelfth-position bound applies.

| r | 2 light pair | 2 other | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper |12|13|16|17|18|18|19|19|20|20|21|21|
| Lower |14|16|18|24|26|28|28|28|28|26|24|22|

Consequently every listed path contains every light neighbour. The final mixed-incidence certificate of PathRank now applies directly. It checks 39 surviving eight-seeds and 431 nine-seeds and the elementary higher-degree bounds. Summing the cancelling prices yields 64·32 ≤ 102F, contradicting 2048 > 2040.

## H = 35

For a = 32 and E ≤ 20 any nonspanning witness would omit between one and five actives by the imported order floor 27. The drop 8s−2 floor(s²/3) is at least eight there. Even the earlier individual excess floor 16 would cost at least 24 in the union. A spanning witness has F ≤ E by inclusion, contradicting Path32. Thus both union excesses 18 and 20 are excluded independently of the induced excess, greedy length and pure mask. The individual theorem is also valid before reduction under its stated hypotheses.
