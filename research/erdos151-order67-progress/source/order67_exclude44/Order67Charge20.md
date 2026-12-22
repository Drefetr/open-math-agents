# Order 67 · Core excess at most 20 when there is no ten

Assume the [44-high hypotheses](Order67Exclude44.md) and maximum degree nine in the critical core. Use the notation, minimum coverages, gains and payments of [the excess-22 argument](Order67Charge22.md). The new conclusion is **B ≤ 20**, so Q has at most 102 edges.

Suppose B = 22. The ambient inner excess A is 22 or 24. In the latter case there is just one extra low edge outside Q. The previous charging proof still applies with one adjustment. For two nonadjacent ambient nines with disjoint neighbourhoods, both directions of extension to a safe ten-set work as before. For two with one common neighbour, at least one of the two edges to that neighbour is in Q and thus marked. Extend one neighbourhood by the opposite nine in a direction where the new edge is marked. The root of that neighbourhood gains at least four. This time the two neighbourhoods cover at most 17 roots, so a payment of just one from this root suffices. Once again each nine spends at most one per incidence and at most four in all. The other cases are unchanged, including the overlap bound at an ambient ten. Thus A = 24 leads to the same contradiction.

Now A = B = 22, the ambient inner graph is Q, and there is one eight and there are 22 nines. Write U for the sum of gains left after the prescribed payments. Retaining this nonnegative term in the previous sum gives

    440 + 12z + U ≤ 444 + 3(E−88)/5 ≤ 447,

since E = 93−z. Thus z = 0 and U ≤ 7. Every low has full ambient degree 13.

Consider each of the eight nines v adjacent to the unique eight. Its neighbourhood has five high contacts from the eight and four from each of eight nines, so w = 37. In the [private-group table for a nine-set](Order67Exclude44.md) we have q ≥ 31. At q = 31, P ≤ 18 gives X ≥ 3q−P ≥ 75. At q ≥ 32 use X ≥ w+q ≥ 69, since selected marked singles number at least one fifth of the marked singles. Hence v gains at least one.

If v pays nothing this unit remains unspent. It cannot pay in a mixed exceptional pair since it is adjacent to the only eight. If v pays toward any pair of nines, its neighbourhood can be extended by another nine to a safe ten-set. The new incidence count is 41. By [the 41-incidence proof](Order67FortyOne.md) the extended set has q = 40 and therefore X ≥ 81. Since the four new incidences increase X by at most eight, the original value was at least 73. Its gain is at least five, leaving at least one unit unspent after at most four payments.

Thus these eight roots alone force U ≥ 8. This contradiction excludes B = 22. The argument uses the previous computer-assisted private-group bounds.
