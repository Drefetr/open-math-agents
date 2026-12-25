# Witness-floor stream for the cap-14 band

This note records the initial search for order at least 27 and excess at least 16. **Both floors are now proved in Lean.** [GeneralWitnessOrder.lean](GeneralWitnessOrder.lean) proves the order bound in the capped host, then combines it with the [intrinsic density theorem](GeneralWitness16.lean). See [the ten-position argument](Cap14Research/order/Sixty.md) and [the density proof](Cap14Research/density/Density.md) for details. The [direct colourability proof](Cap14Research/README.md) uses only the older intrinsic floors 21 and 8.

## Reduce the excess search

Set q=order Q and e=exc Q. GeneralLower.even_exc gives even e, and the witness minimum-degree theorem gives e>=0. Under q>=27, GeneralLocal.lean's weak-price inequality 760*q<=1524*e would suffice for e>=16 at q>=29: 760*29=22040>1524*14=21336. At q=28, the only weak-price survivor with e<16 is (28,14), eliminated by strict density q<2*e. At q=27, the weak price and strict density still permit exactly e=14. Thus a possible proof route is weak price for witnesses with q>=27 and e<=14, small-order non-equality at (28,14), and a separate exclusion of (27,14). Weak price itself is a genuine remaining input; it is a field of GeneralLocal.PriceTests, with GeneralLocal.weakPrice and individual consuming those tests. One should not take those declarations as unconditional graph bounds.

In the old path-rank proof, 64*q<=102*e implies e>=18 for all q>=27 in its range. The weaker target needs only the exclusion of (27,14) if the density inputs are available. The source is order67_lean/pathrank/Main.lean's individual. It requires local seed admission, prescribed-core placement and price tests (PathRank.Inputs). Its proof therefore identifies candidate local tests to prune, without establishing their coverage at cap 14.

## An early structural constraint on a hypothetical (27,14) survivor

A witness at (27,14) has 115 unordered edges. Let L consist of its vertices of witness degree 8, and H of the other support vertices. The minimum-degree and excess identities give |L|>=13, since every vertex of H contributes at least one excess. Then Q[L] has **at least three unordered edges**.

Proof. If Q[L] has at most two edges, at most four vertices of L have an L-neighbour. Suppose h in H has at most one H-neighbour. A contact to any isolated vertex l of Q[L] is impossible: the edge hl belongs to two different witness triangles, and both third vertices must be in H. Therefore h can have at most four L-neighbours and one H-neighbour, contrary to its witness degree of at least nine. Hence Q[H] has minimum degree at least two and at least |H| edges. Degree summation on L then gives

    115 = e(Q[H]) + 8*|L| - e(Q[L])
        >= |H| + 8*|L| - 2
         = 27 + 7*|L| - 2 >= 116,

a contradiction. This only uses K4-freeness and witness minimality. In Lean the exact inputs are GeneralLower.witnessDegree, GeneralLocal.minimal_two_triangles, the support/degree sum in GeneralLower.even_exc, and the degree partition across L and H. All degrees and triangles here are in Q. This reduces a future low-excess search to graphs with actual light-light edges but does not eliminate the surviving profile.

## The original order-floor obstacle

GeneralLocal.twelve_of_witness supplies the intrinsic bound q>=12 using a witness triangle, minimum degree eight and K4-freeness. Its proof has no host-cap dependence. The order-67 result at 27 has additional structure. In order67_lean/exterior41/Transfer.lean, order27 requires Room (a floor of 16) and Inputs, including private-group coverage, the AllCaps/Failure65 condition and surviving-row coverage with nonpositive checked prices. The entry26/entry33 corollaries supply Room using the order-67 high count. order67_lean/master/Room.lean's room26 also uses high-count and catalogue data. The initial analysis did not replace those inputs. The new proof exploits 59 exterior vertices if the order is at most 26. See `Order27.limits_of_exterior` and `Order27.order_of_limits`. The density proof separately clears the small survivors.

The contact and witness streams are independent of the earlier band theorem. Its original hypothesis of excess at least 18 has not been weakened in place.
