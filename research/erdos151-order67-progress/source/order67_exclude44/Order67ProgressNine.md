# Order 67 · Five eights and eighteen nines

**Historical stage.** The [closing proof](Order67Finish44.md) excludes all four profiles below in one argument.

Under the [44-high hypotheses](Order67Exclude44.md) a counterexample requires all 23 lows in the critical core. Its degree sequence is now forced to be five eights and eighteen nines, giving 101 edges. The previous 22-active exclusion still applies. This is a computer-assisted reduction outside Lean.

## Logical dependencies

* The [last eight records](Order67FinishTen.md) complete the maximum-ten case, following the 35 and 34 boundaries and the [earlier reductions](Order67Progress35.md).
* At maximum degree nine there is [no triangle-free eleven-set](Order67ElevenSide.md). The [independent extension argument](Order67IndependentNine.md) then shows that any nonadjacent pair including a nine has an edge among its common neighbours.
* Combining that argument with [link recolouring](Order67FixedLight.md) gives the [nine-centre bound](Order67CentreBudget.md). Every nine satisfies 2t − s ≤ 20 and the population b of nines is at least 18.
* The successive coverage bounds on the excess are [22](Order67Charge22.md), [20](Order67Charge20.md) and [18](Order67Charge18.md). These prove b = 18. In particular the use of core neighbourhoods for the last bound permits extra ambient edges.

Choose a nine v maximising the edge count e among the thirteen vertices outside its closed neighbourhood. Write s for the number of nines in its link and t for its link edge count. The four necessary profiles in remainingNine.csv are obtained by taking b = 18 in domainCentreBudget.csv.

| e | (s,t) |
|---:|---|
| 36 | (4,11), (5,12), (6,13) |
| 37 | (4,12) |

Let c be the cut between the two degree classes. The five eights induce at most six edges by Mantel's bound if triangle-free. If they contain a triangle each remaining vertex sees at most one vertex of the triangle by the light-diamond exclusion, giving at most six again. Thus c ≥ 28. Put D(v) = 20 − 2t + s at each nine. If T is the triangle count, the two degree sums of link sizes give the identity

    Σ₉ D(v) + 2 Σ₈ (12 − t) + 6(T − 101) = 36 − c ≤ 8.

Every summand is nonnegative by the rank and link bounds. There are at least ten nines with D = 0, and T is 101 or 102. These restrictions are simultaneous. No realisation of a numerical profile is asserted.

Further consequences about complements of triangle-free ten-sets are given in the [removal proof](Order67TenRemoval.md) and [minimum-edge argument](Order67MinimumTenSet.md). They are independent of the last population calculation.

## Replay

Use the preceding linked replays for the earlier boundaries and input catalogues. From this directory with the sibling proofs present, the following short checks start from the stored survivors. The full computations are described in each proof.

    bash replayFinishTen.sh --short
    bash replayElevenSide.sh --short
    bash replayIndependentNine.sh --short
    python3 -B centreBudget.py | cmp domainCentreBudget.csv -
    g++ -std=c++17 -O3 twelveGroups.cpp -o /tmp/twelveGroups
    /tmp/twelveGroups | cmp twelveGroups.txt -
    awk -F, 'NR==1 || $4==18' domainCentreBudget.csv | cmp remainingNine.csv -
