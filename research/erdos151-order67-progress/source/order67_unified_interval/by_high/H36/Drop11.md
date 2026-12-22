# H36-D11 · Losing eleven vertices and prescribing paths at excess 22

Use the individual witness Q and hypotheses of [H36-F20](Small.md) before assuming F=20. The first result holds at any excess. Run `python3 -B Drop11.py` here with the same seed options and dependencies as Check20.py. Both results use imported computer-assisted lemmas outside Lean.

## Excess drop on an eleven-set

For S any eleven vertices of Q, the excess drop Δ on removing S satisfies

    Δ = 88 − C ≥ 24,   C = Σ_{x∈S} (kₓ − 2(dₓ−8)),

where d is degree in Q and k degree in Q[S]. We bound C strictly below 66 and use parity.

Split S into r lights L (degree eight in Q) and h heavies H, r+h=11. At each x let l,p count its L,H neighbours in S and a,c,b count the LL,LH,HH edges of its link restricted to S. Thus k=l+p and t=a+c+b triangles of Q[S] contain x. At d=8,9 restrict each historical seed **before path filtering** to every subset of its positions. For d≥10 use 10 in the objective and allow every k≤10. Here

    a ≤ ⌊l²/4⌋,   b ≤ ⌊p²/4⌋,   c ≤ lp,   t ≤ ⌊k²/4⌋,   2a+c ≤ 4l.

The first four bounds follow from triangle-freeness of the link and the last from the eight-link codegree bound at each light position. Require the appropriate counts of each class to be available in S excluding x.

The following charges have zero sum for the first three rows, by double counting the indicated edges and triangles. The remaining rows have nonpositive sum.

| Count | Light x | Heavy x |
|---|---|---|
| LH | p | −l |
| LLH | c | −2a |
| LHH | 2b | −c |
| All | 2k²−2t−11k | 2k²−2t−11k |
| LL to L | (2l−r)l−2a | 0 |
| HH to H | 0 | (2p−h)p−2b |
| HH to L | 0 | (2l−r)p−c |
| LL to H | (2p−h)l−c | 0 |
| LH to L | lp−rp−c | l² |
| LH to H | p² | lp−hl−c |

For the fourth row sum over each edge xy the bound kₓ+kᵧ≤11+number of common neighbours in S and double the sum. For each subsequent row do this only on the indicated edge class, restricting both endpoint counts and common neighbours to the target class. For equal endpoint classes double this sum. The subtractions for common neighbours then give exactly the displayed triangle terms.

For each h the checker takes one vector PRICE[h] of integer coefficients, nonnegative from the fourth onward. At each class it takes the maximum of 100000(k−2(d−8)) minus the dot product of the charges with that vector. Summing the maxima with multiplicities r,h bounds 100000C from above. The largest bound over h is 6565222, as required.

## Consequence for a failed path at F=22

Assume n=30 or 31 and F=22. For any failed prescribed two-edge path in the link of v take the same minimal failure and use the same notation r, W, Kᵢ as in [the path proof](Small.md), resetting r to the number omitted. Then r≤2. If r=2 and the omitted pair is adjacent, both members of the pair must be light.

First exclude order 19 of the failure even when three or more Q vertices have degree thirteen. The pivot proof of [Path19](../../critical_transfer/round3/Path19.md) needs a member of W of degree at least nine in the failure. Otherwise all sixteen members have degree eight. Their eight-seeds with path positions marked heavy apply by free-edge minimality as in Round 11 (critical_transfer/round11/Proof.md at the comparison revision). More explicitly, the light-star, diamond and root restorations use only centres in W, and work for arbitrary colours on fixed chords, so they preserve the two prescribed edges. Each such seed requires at least two heavy positions, and when there are just two they are nonadjacent. This is checked on the full seed file. Thus the path has at least 32 contacts to W. Its three vertices have degree at most twelve each since they lost v, so four path incidences leave exactly 32 at most. Equality forces every W member to see just the two endpoints. This leaves the middle vertex at degree two, contradicting equality. The pivot therefore exists, and the same nine-position argument as in [PathRank](../../simultaneous_selection/round5/PathRank.md) applies, including its treatment of exceptional graphs. Together with the smaller-order tests this gives r≤11 and r=11 requires n=31.

Use the folded-column rank inequality of [H36-F20](Small.md), now

    760(n−r−3)+312 ≤ 1524(22−Δ+Σᵢ(8−Kᵢ)) + Σᵢ gain(Kᵢ,i).

For r=3 use the three cases there. For r=4 through 11 use the same bounds with the last replaced by 24 as proved above. For r=2 test an adjacent omitted pair with at least one heavy, hence Δ≥16. A path vertex with Kᵢ=6 has degree eight in Q and sees both omitted vertices. Two adjacent path vertices of this kind would give a K₄. The checker enumerates the remaining possibilities for Kᵢ in these cases. The right side always falls short by at least 48.

In particular every light neighbour missing the path is omitted, so there can be at most one. If there is one then v is light as well. Every other off-path neighbour of v adjacent to the missing light must then have Q degree at least ten, since it lost both omitted vertices and still needs eight spokes in the failure.
