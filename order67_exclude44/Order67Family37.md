# Order 67 · Closing the 37-edge family at a ten

Under the hypotheses and previous reductions in [Order67Family38.md](Order67Family38.md), choose a ten v maximising the weight s of its neighbourhood S, breaking ties by minimising the number e of edges in its twelve-vertex residual R. The weight of a vertex of the critical core Q is its degree minus eight. Let t count edges in S and B denote the total weight.

**Result.** This pivot satisfies 28 ≤ e ≤ 36. All 184 profiles at 37 are excluded. A minimum-e ten also has e ≤ 36, eliminating its 210 profiles at 37. An arbitrary ten can still have a numerical profile at 37 or 38. The 44-high case remains open.

## The census

At e = 37 the preceding common-neighbour argument excludes degree eight in R. The degree sum is 74, so at least two vertices have degree seven. The neighbours of a degree-seven root must span at least 37 − 7 − 4·7 = 2 edges. Use the generation proof in [the 38-edge census](Order67Family38.md), widening the base list to this threshold and keeping exactly 37 edges.

For each degree-seven vertex i sort the seven values

    8 deg_R(j) + |N_R(i) ∩ N_R(j)|,    j adjacent to i in R.

Choose a root with lexicographically largest sorted tuple. Every eligible graph has such a root and its induced link occurs in the base list. Discard a labelling if a strictly larger tuple occurs elsewhere. Ties are kept. This choice operates within R and does not change the distinguished ten v of Q.

| Stage | Count |
|---|---:|
| Base graphs | 104 |
| Completed labellings | 16,986,628 |
| After removability, codegree and root choice | 5,117,128 |
| After direct orientation | 1,678,133 |
| Distinct representatives | 378,219 |
| After orientation in representative order | 105,619 |
| After internal link signatures | 105,619 |
| After neighbouring weight lower bounds | 105,603 |
| With a possible profile and weight assignment | 100,609 |
| After local exchange and pivot propagation | 49,982 |
| After simultaneous weights and joint exchanges | 9,106 |
| After local exchange with larger budget | 1,109 |
| After owner and joint contact tests | 8 |
| After simultaneous contact embeddings | 1 |
| After the tied-link and owner tests below | **0** |

The direct orientation budgets are 4,000 on the original labelling and 15,000 after relabelling. Changing the order changes the search. Success requires a verified orientation. A failed or exhausted search leaves the input in play. The remaining stages apply [the transfer tests](Order67Transfer.md) and the 38-edge maximum-weight restrictions to the 184 profiles. The exchange orientation budgets are 4,000 then 100,000. The last computation runs on all eight representatives, including the one left by the earlier embedding test.

## A constraint on all rows through a ten

For x a ten in R, define its remaining allowance

    λ(x) = s − weight(N_R(x)).

It is nonnegative by maximality. If zero, every neighbour of x in S is light. Suppose t = 20 and λ(x) = 1. Any positive contact weight uses the entire allowance, yielding sₓ = s. Since e = 12 + B/2 + t − s, the tie rule gives tₓ ≥ 20 and hence equality.

In this event N_R(x) is an induced subgraph of a twenty-edge ten-link. The omitted positions form the contact set, which contains an edge. A degree-five position is heavy since every eight-link has maximum degree at most four. Thus at most one omitted position can have degree five. The two twenty-edge links yield 37 possible signatures after these deletions, computed in tied37.py. For each retained vertex record the multiset of internal degrees of its retained neighbours, then sort these records. Multiplicities are encoded as base-16 digits. Signature collisions only admit extra candidates.

**If this signature is missing, every contact of x must be light.** One failed tie test therefore restricts every row containing x, including rows selected to discharge an obligation elsewhere.

## Counting distinct owners

For u in S, its row M is its neighbourhood in R. A candidate owner of weight k must have degree 7 + k − |M| in S. At t = 20 this lies between three and five by the catalogue. If k = 2, the row weight is at most s − 2 because u already sees v. Restrict any row containing a light-only contact requirement to owner weight zero. Intersect these restrictions with the owner types allowed by the preceding contact tests.

Each selected row occurrence represents a distinct vertex of S. Equal masks can occur more than once. As in the joint search, a single selected row is credited everywhere it can serve, so a genuine completion never needs to spend the same owner twice. For every nonempty subset U of the three weight classes, count selected occurrences whose possible owners all lie in U. That count cannot exceed the total population of U in S. This is the necessary direction of Hall's condition. All seven tests are applied before extending a partial selection. The new tests in cross.cpp are enabled only for the final contact computation at t = 20.

## Numerical consequences

| Choice | Previous profiles | New profiles | Edge range |
|---|---:|---:|---:|
| Maximum s then minimum e | 8,375 | 8,191 | 28–36 |
| Minimum e then maximum s | 9,854 | 9,644 | 28–36 |
| Arbitrary ten | 10,749 | 10,749 | 28–38 |
| Maximum e at a nine if there are no tens | 186 | 186 | 35–42 |

The choices overlap. The table in domain37.csv records necessary conditions only. The 408 arbitrary profiles at 37 and 259 at 38 are not witnesses. The filtering checks that the population admits a maximum-s profile, with the two-unit improvement from the previous proof at 38.

## Reproduction

Run in order67_exclude44 alongside the prior proof directories and their catalogues. Use GCC C++17 with assertions enabled, Python 3.10+, Bash and GNU utilities. The full run starts with the links. The short run starts with candidates37.txt.

    bash replay37.sh
    bash replay37.sh --short

The checkpoints candidates37.txt, last37.txt and unresolved37.txt contain respectively 9,106, eight and one records before the subsequent tests. Each gives e, a charge cap and twelve adjacency masks. The final output is empty. The two hash manifests bind the stages. This is a computer-assisted reduction dependent on the earlier catalogues. The new reasoning and computations have not been formalised in Lean.

## Next boundary at 36 edges

There are 336 maximum-s profiles at 36. For **195 of them** the residual has maximum degree at most seven. The other 141 have t = 20. Even in these profiles a degree-eight vertex faces additional restrictions.

### Two light common neighbours

Let v and x be nonadjacent tens with exactly two common neighbours u,w, both eights and adjacent. Write dᵥ(u) for the degree of u in the link at v. In the link at u, the positions v,x are nonadjacent and their unique common neighbour is w. The seven eight-links give 160 ordered pairs of this form. In every case

    dᵥ(u) + dₓ(u) ≤ 6.

The same bound holds at w. Suppose both ten-links have at least 19 edges. Test the potential light positions in each using the previous codegree-five and rooted codegree-four endpoint tests. For ordered edges between two potentially light positions, the catalogue gives the following counts.

| Link edges | Degree sum 6 | Degree sum 7 | Degree sum 8 |
|---|---:|---:|---:|
| 19 | 2 | 34 | 80 |
| 20 | 0 | 0 | 40 |

Adding the two upper bounds gives at most twelve. Each link therefore has degree sum exactly six on the common edge. Both positions then have degree three in both links.

Apply the [endpoint obstruction](Order67Census.md) to the edge vu. When matching the three shared positions between the links at v and u, **the position w must match itself**. The other two positions may be permuted. For each of the two ordered degree-sum-six possibilities and the 32 ordered pairs in the eight-links with degrees (3,3), test both permitted matchings of the shared positions against the two families of projected spoke colourings. In all 64 cases no matching supports an obstruction. For any colouring after deleting v,u, some pair of spoke strings lacks a common zero or a common one, and the edge vu can receive the missing colour. This contradicts criticality. In particular, the two ten-links cannot both have at least 19 edges.

There is a stronger one-sided observation when tᵥ = 20. Both light endpoints must have degree four in that link. Thus both have degree two in the link at x. An adjacent pair of degree-two positions occurs only in ten-links with at most 16 edges, by the same catalogue.

### Application at 36

Let v again be the chosen pivot and suppose x has residual degree eight. It is a ten and the two common neighbours are its adjacent contacts. The degree bound from the preceding proof forces t ≥ 19. If t = 19, R has weight 8 + s. The three nonneighbours of x in R weigh at most six together, so its internal neighbours weigh at least s. Hence the contacts are light, sₓ = s and the tie rule forces tₓ ≥ 19. The preceding argument excludes this case.

If t = 20, R has weight 6 + s. Thus x has internal neighbouring weight at least s − 2. Its contacts have total weight at most two. If both are light, tₓ ≤ 16 and eₓ = 36 + tₓ − 20 + s − sₓ ≤ 34. Otherwise the contact weights, unordered, are (0,1), (0,2) or (1,1).

Run the catalogue and profile checks with

    python3 -B boundary36.py

The counts at t = 16,17,18,19,20 are respectively 6,25,62,102,141. At 36 the average residual degree is exactly six. A future census must include the six-regular case as well as maximum degree seven and the remaining degree-eight possibilities. The current work does not exclude 36.
