# Order 67 · Forced tens at residual degree seven

Continue [the paired exchange proof](Order67Paired36.md) in the hypothetical 44-high case. In the 23-vertex critical core Q choose a ten v maximising neighbouring weight s, breaking ties by minimising the residual edge count e. Write S for its neighbourhood, t for the edge count in S, and R for the graph on the other twelve vertices. Weight means degree in Q minus eight. Assume e = 36.

**All profiles at t = 18 and all profiles with s ≤ 4 are excluded. This reduces 207 profiles to 129.** The preceding proof already forces maximum residual degree seven and at least one ten at that degree. This argument uses those conclusions for the chosen pivot only. It is a computer-assisted reduction, and the new steps have no Lean formalisation.

## Turning local failures into forced degrees

A position of degree seven in R is either a nine with two contacts in S or a ten with three. Test the nine alternative separately at every such position using the paired contact catalogue and both exchange orientations. Mark a position when every possible pair fails. Then every marked position must be a ten. A positive test for the nine alternative imposes no restriction on the ten alternative. In particular, it is legitimate to impose all the failed tests simultaneously even though each successful test may use a different completion.

The starting file is the verified 232,084 representatives after the three direct orientation orders in generation7.sha256. The paired test uses 6,000 search nodes per orientation and keeps timeouts as possibilities. This differs from the earlier all-nines pass, which stopped at the first failure. No relabelling is performed after this step.

| Marking result | Representatives |
|---|---:|
| Every degree-seven position forced to be a ten | 108,405 |
| Some but not all forced | 119,592 |
| None forced by this local test | 4,087 |

Even in the last group, the previous global argument requires a ten somewhere among the degree-seven positions. The number of marks is a lower bound on the required number of tens. It gives no upper bound.

## Why the 18-edge case is especially constrained

For any ten x of residual degree seven, let C be its three contacts in S, and Y the four other vertices of R not adjacent to x. Write sₓ for its full neighbouring weight. Since the total weight on R is 46 + s − 2t,

    sₓ = s + 44 − 2t − w(Y) + w(C).

At t = 18, maximality gives 8 + w(C) ≤ w(Y) ≤ 8. All of Y are tens and C consists entirely of eights. Also sₓ = s, so the link at x must have at least 18 edges by the tie rule. This applies at every marked position and at every further ten assigned degree seven. The weight search enforces the equality through the population counts and the neighbouring-weight bound, without guessing individual contacts.

## Simultaneous weight tests

For each profile in domainPaired36.csv under consideration, require the given counts of eights, nines and tens in R. Start with the induced link signatures and the two-contact common-neighbour test. Restrict every mark to weight two. Apply the earlier codegree, light-edge and neighbouring-weight restrictions. At a ten whose internal neighbouring weight equals s, the maximum full ten-link size associated to its signature must reach t.

At a completed assignment require at least one ten of residual degree seven. For every ten i in R let Yᵢ be the nonneighbours of i in R other than itself. At y in Yᵢ, put cᵧ = 8 + wᵧ − d_R(y). Apply the [pivot transfer inequalities](Order67Transfer.md). In particular the sum of cᵧ over Yᵢ must be at least d_R(i). The degree of y in the residual at i is at most its degree within Yᵢ plus cᵧ. This upper bound must reach three. At equality the known neighbours there span at most one edge. Also i,y can have at most 5 + wᵧ internal common neighbours.

If S contains j nines and k tens, a residual vertex with c contacts can see at most min(j+k,c) + min(k,c) weight across the cut. Bound that quantity further by the vertex's unused neighbouring-weight allowance. At a ten use s for the full allowance. The sum of the resulting upper bounds must reach 3s since every S row has size at least three. These conditions are checked again on the weight assignment used for the joint exchanges.

## The t = 18 computation

| Stage | Representatives left |
|---|---:|
| Marked census, including records with zero marks | 232,084 |
| After induced link signatures and lower neighbouring weights | 231,788 |
| Compatible with at least one of the 18 profiles | 186 |
| After local exchanges | 44 |
| After simultaneous weights, centres and owner restrictions | **0** |

The final passes use the earlier transfer and joint centre tests with 100,000 orientation nodes. A search reaching a budget retains the current possibility. The checkpoint triple18.txt records e, the maximum compatible charge, the forced-ten mask and the twelve adjacency masks. Bit i denotes position i in the original representative. The same mask is used when recomputing the charge and testing exchanges.

## Excluding small neighbouring weights

For each of the other two possible link sizes restrict the profile domain to s ≤ 4 throughout. The maximum charge 40 + s − 2t is then six for t = 19 and four for t = 20. This makes the joint exchange test effective even with many eligible weight assignments.

| Stage | t = 19 | t = 20 |
|---|---:|---:|
| Profiles with s ≤ 4 | 26 | 34 |
| Representatives compatible with these weights | 26,887 | 50,168 |
| Local exchanges, budget 4,000 | 17,668 | 24,452 |
| Joint test at that budget | 1,438 | 55 |
| Strong local checks, budget 100,000 | 159 | 7 |
| Joint test with owner restrictions | 1 | 1 |
| After contact checks | **0** | **0** |

The last two inputs both have empty forced masks. Their charges are six and four respectively. For these inputs incidence.py regenerates possible contact tuples from the adjacency masks. The final test adds the earlier exact incidence restrictions, the tied-link check where t = 20 and the support test in support36.hpp. For positions with two or three contacts a real completion supplies a whole tuple of roles, including the required centre roles. Removing roles with no such tuple and rows with no remaining role preserves any real completion at every iteration. The test allows different witnesses for different positions. No weighted conflict certificate was needed.

## Consequence and remaining cases

At e = 36 the identity e = 12 + B/2 + t − s gives B = 48 − 2t + 2s. Here B is the sum of weights on the whole core. Reading the remaining ranges in domainTriple36.csv gives

| Link edges t | Prior profiles | Removed | Left | s | B |
|---|---:|---:|---:|---|---|
| 18 | 18 | 18 | 0 | — | — |
| 19 | 65 | 26 | 39 | 5–7 | 20, 22, 24 |
| 20 | 124 | 34 | 90 | 5–9 | 18, 20, 22, 24, 26 |

Thus B ≤ 16 forces e ≤ 35 at the selected ten. Across all e the heavy10 domain drops from 8,062 to 7,984. Other pivot choices are unchanged. The 44-high exclusion remains open.

For planning, countsTriple36.csv records independent weight tests for all 189 original profiles at t = 19 or 20. Counts overlap. Their unions have size 80,590 and 182,848 respectively before restricting s. The smallest two open profiles each have just 70 weight candidates. Both have t = 19, s = 6 and seven tens in R. They can be tested together by restricting the domain to those parameters in both weight and exchange passes. A positive weight count alone gives no completion.

## Replay

Run in order67_exclude44 with the earlier catalogues and sibling proof directories, GCC C++17 with assertions enabled, Python 3.10+, Bash and GNU utilities.

    bash replayTriple.sh
    bash replayTriple.sh --short

The short run begins at triple18.txt and the two checkpoints preTriple19.txt and preTriple20.txt. It verifies the subsequent hashes and regenerates the reduced domain. The full command also rebuilds the census and per-profile counts. Results were obtained in stages from the prior census whose SHA-256 matched generation7.sha256. The short replay was run successfully. No end-to-end rerun of the full command is claimed.
