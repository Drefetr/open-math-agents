# Order 67 · Forced tens at residual degree seven

Continue [the paired exchange proof](Order67Paired36.md) in the hypothetical 44-high case. In the 23-vertex critical core Q choose a ten v maximising neighbouring weight s, breaking ties by minimising the residual edge count e. Write S for its neighbourhood, t for the edge count in S, and R for the graph on the other twelve vertices. Weight means degree in Q minus eight. Assume e = 36.

**All 18 profiles at t = 18 are excluded.** The preceding proof already forces maximum residual degree seven and at least one ten at that degree. This argument uses those conclusions for the chosen pivot only. It is a computer-assisted reduction, and the new steps have no Lean formalisation.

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

Run in order67_exclude44 with the earlier catalogues and sibling proof directories, GCC C++17 with assertions enabled, Python 3.10+, Bash and GNU utilities.

    bash replayTriple.sh
    bash replayTriple.sh --short

The short run begins at the 186-record checkpoint. The results were obtained in stages from the prior census whose SHA-256 matched generation7.sha256. The short replay matched all its intermediate hashes. The 44-high exclusion remains open.
