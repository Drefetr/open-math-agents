# Order 67 · Nine centres at a nine

Assume [the 44-high hypotheses](Order67Exclude44.md) and maximum degree nine in the 23-vertex critical core Q. Write a and b for the numbers of eights and nines. For any nine v, let S be its neighbourhood and R the other thirteen vertices. Write t and e for the numbers of edges in S and R, respectively, s for the number of nines in S and r for the number of eights in R.

**At every nine, 2t − s ≤ 20 and e ≤ 37. The core has 18, 20 or 22 nines.** At a nine maximising e, only eleven numerical profiles remain, all at e = 36 or 37.

## Charging the centres

We use two [independent-extension results](Order67IndependentNine.md).

* Every x in R has a contact set Cₓ = N(x) ∩ S containing an edge.
* Suppose A is a triangle-free ten-set and v is a vertex outside A with at most one neighbour among the other twelve vertices outside A. Those twelve vertices span at least 35 edges.

In the [preliminary count](Order67IndependentNine.md) the set I of independent contacts is now empty. Consequently 2e + r − 65 ≤ 9 + r, giving e ≤ 37 at every nine. We have

    e = 20 + b/2 + t − s,     r = 14 − b + s.

Consider the positions x in R with two or three contacts. Their residual degree dₓ is at least five. Charge the vertices of S as follows.

| Contacts of x | Charge assigned by x |
|---|---|
| An edge | One to each endpoint |
| A two-edge path | One to its middle |
| An edge and an isolated vertex | One half to each endpoint of the edge |

These exhaust the possibilities by triangle-freeness. Every charged vertex u is a centre, meaning that it meets every edge of Cₓ.

Suppose distinct x and y charge the same u. Consider

    A = (S minus u) ∪ {x,y}.

Each contact set becomes independent on deletion of u. Thus A is triangle-free unless xy is an edge and x,y have some common contact z other than u. Suppose first that A is triangle-free. The vertex v sees just u outside A. The row Mᵤ = N(u) ∩ R has size at most six since u sees v and at least two neighbours in S by minimum edge codegree. The twelve vertices other than v outside A span

    m = e − dₓ − dᵧ + 1[xy is an edge] + |Mᵤ| − 2.

Indeed u replaces both x and y, and both belong to its original row. This gives m ≤ 37 − 5 − 5 + 1 + 6 − 2 = 32, a contradiction.

Consequently xy is an edge and there is a shared z in S other than u. The edge uz is impossible by K₄-freeness. Each contact set has at most three vertices and an edge through u, so z must be the isolated vertex in each. Both charges are one half. Also all positions charging u are pairwise adjacent by this same argument. At most two can do so since they lie in the triangle-free neighbourhood of u. **Every u receives at most one unit.**

Writing cₓ = |Cₓ|, the total charge is the sum of max(0, 4 − cₓ). The contact sum is 117 − r − 2e by the degree sum in R. Hence

    9 ≥ Σ max(0, 4 − cₓ) ≥ 52 − (117 − r − 2e) = 2e + r − 65.

It follows that 2e + r ≤ 74 and thus 2t − s ≤ 20. If e = 37 every residual position is a nine, no contact count exceeds four and every u receives exactly one unit.

## The cut between the degree classes

Let c be the number of edges between eights and nines, and T₈,T₉ the sums of link edge counts in those classes. The [light-link bounds](Order67Transfer.md) and the new inequality give

    T₈ ≤ min(8a + c, 12a),     2T₉ ≤ 20b + (9b − c).

Combining both bounds on T₈ separately with the rank inequality T₈ + T₉ ≥ 3(92 + b/2) gives

    184 − 10b ≤ c ≤ 2b.

Hence b ≥ 16. At b = 16 the seven eights induce at most twelve edges. If they contain a triangle, every other eight sees at most one of its members by the light-diamond exclusion. Deleting the triangle loses at most seven edges, leaving at most four on the remaining four vertices if triangle-free and at most four if they also contain a triangle. Otherwise the triangle-free bound is twelve by Mantel's theorem. Thus c ≥ 56 − 24 = 32. Equality holds throughout the bound using T₈ ≤ 12a, so every light link has twelve edges. The seven eights must achieve equality in the triangle-free bound and induce K₃,₄.

Take an eight with four light neighbours. These neighbours are independent in its link. Some position of the link has degree four. Otherwise the link is cubic by its twelve edges, and the independent four-set accounts for all twelve edges across its cut, contradicting the nonbipartite link condition. A degree-four position w must be a nine by the light endpoint bound. By [the endpoint table](Order67Census.md) a nine with a light neighbour at link degree four has at least fourteen link edges. Thus w has at least eight nine neighbours by 2t − s ≤ 20. Its four common neighbours with the chosen eight must all be nines. But the eight has only four nine neighbours including w itself. This excludes b = 16.

## Replay and scope

Apply these restrictions to the maximum-nine rows of domainFixedLight.csv. The other pivot conventions are omitted. The three b values 18, 20, 22 leave 3, 3, 2 rows respectively at e = 36 and one each at e = 37. Run with assertions enabled from order67_exclude44.

    python3 -B centreBudget.py | cmp domainCentreBudget.csv -

The script checks the endpoint implication and integer arithmetic. The graph argument uses the prior computer-assisted exclusions and is outside Lean. No graph realisability is asserted.
