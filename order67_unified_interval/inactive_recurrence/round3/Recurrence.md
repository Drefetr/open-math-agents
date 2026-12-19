# The 22 ceiling at 42 highs

Use the reduced noncolourable order-67 host. All 25 lows form the active set A. We count internal bare edges B, induced marked excess e and total active slack u as in [closure43](../closure43/README.md). There are 42 exterior vertices. Write k(y) for a vertex's number of contacts into A and K for the sum, so K=125−e−2B−u. The exterior admits a good colouring. Take one colour together with the inherited bare edges for a triangle-free comparison whose independent sets are safe. All contacts count in the original host. In particular a marked contact costs one, just as a bare one does.

## Lower bounds for sums on safe exterior sets

| B | Five | Six | Seven | Eight |
|---:|---:|---:|---:|---:|
|0|7|12|15|19|
|1|6|11|15|18|
|2|6|10|14|17|
|3|5|9|11|17|

The active vertices missed by a safe t-set have safe cap 13−t. At t=5 use [Nineteen](../../pure_neighbourhoods/five/Nineteen.md) and the extension result at the end of [Caps](../../pure_neighbourhoods/five/Caps.md). At B=0 the maximum missed is 18. With B positive it is at most 17+B for B≥2 and at most 19 for B=1. Indeed a missed set of size at least 18+B would contain a bare-free eighteen on deleting a cover, forcing size at most 19. For six and seven use the cap-seven and cap-six one-edge bounds in Caps, with the stronger results of [Restore67](Restore67.md) and [Bare7](Bare7.md). For eight use [RestoreOne](../closure43/RestoreOne.md), [Restore8](Restore8.md), and [RestoreExtra](RestoreExtra.md). Only the last row needs RestoreExtra, since the two-edge case follows also from Bare7 and EightThree.

## Independent prefixes and a diameter test

Use the independent-prefix recurrence of [Contact](../../pure_neighbourhoods/round3/Contact.md) with these new floors. This is the contribution at commit 48cb507. [Recurrence.cpp](Recurrence.cpp) keeps the recursion and replaces the floors and final scan. [Independent.py](Independent.py) repeats the upper-end test with the opposite score 3−k.

Keep counts p of contact classes zero through three, together with the size t and cost w of a safe prefix. The remaining vertices are nonneighbours of the prefix in the comparison. An independent extension in the comparison is safe jointly with the prefix. Return failure below a floor. One may stop with a pass if even the cheapest extensions through size eight meet all floors. For i more vertices the first R(3,i) cheapest must include an independent i. Even the i most expensive of them must therefore suffice. Use the bounds 1,3,6,9,14,18,23,28 from the cited recurrence.

For each nonempty class v pick a vertex of minimum degree within that class. Its class degree is at most half the class size by triangle-freeness. Try all possible neighbour counts in the four classes, at most 13−v in total. This neighbourhood is independent and must pass every cheapest-subset test alone and with the prefix. Remove the vertex and its neighbours, extend the prefix by this vertex, and recurse. Some choice must work for each class. This follows by induction on the number left, since the actual comparison provides such a choice. A pass is only a necessary condition.

Run this on the classes through two and through three. The number through two is at most 22 for B≤1 and 27 otherwise by the seven and eight floors. Let g count the vertices of cost at least four. Include every possible K between the cost with g fours and the cost with g thirteens, up to 109−2B by e≥16.

For a vertex of cost v=0 or 1 take its **actual exterior neighbours**. Their neighbourhood histogram through three must pass every safe-subset test, since any neighbourhood is safe. No minimum class degree condition is applied. Delete these neighbours and the vertex. A comparison independent set in the remaining four classes extends by the vertex, so the same recurrence must pass with this one-element prefix. Count at most r additional neighbours of cost four or higher, where r is the lesser of g and the available degree capacity. These contribute at most 4r plus the lesser of 9r and the excess cost over g fours. The total exterior neighbour count must be at least 6−v. Their total contacts must be at least 25−13v by diameter two, since each direct contact accounts for itself and at most twelve further active positions.

| B | Minimum K before diameter | Minimum after | Surviving (K,p,g) |
|---:|---:|---:|---:|
|0|104|104|327|
|1|100|101|2,100|
|2|97|98|4,007|
|3|89|89|10,221|

At B=2 and K≤97 the only preliminary rows have K=97 and g=0. The table gives the possible neighbour counts (k₁,k₂,k₃) of a one-contact vertex after the recursive test, before applying diameter. There are no zeros.

| Population (k₁,k₂,k₃) | Neighbours | Largest cost |
|---|---|---:|
|(11,7,24)|(4,1,0)|6|
|(6,17,19)|(3,2,0), (3,2,1), (4,1,0)|10|
|(5,19,18)|(2,4,0)|10|

Every row fails the required twelve. The independent Python check tests for a neighbourhood paying at least twelve directly.

## Conclusion

If e≥24, B≤3 by the ambient bound e+2B≤30. For B=0,1,2 the respective upper bounds on K are 101,99,97, all impossible. At B=3 use [Prices](../closure43/Prices.md) at t=665 and N≥15 by [EightThree](../closure43/EightThree.md). All marked-cut terms together are nonnegative by peeling in the reduced host. This requires 665·30+58·15 ≤ 20185+600, false by 35. Hence **e≤22** by parity. At B=0 the lower bound 104 gives e≤20. This uses the diameter and reduced-host assumptions in addition to the safe-set tests. The result is confined to this branch.
