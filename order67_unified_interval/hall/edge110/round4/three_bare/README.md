# Three bare edges exclude the induced 110-edge layer

**Result.** At reduced H = 42, the case with 110 induced marked edges on A and three induced bare edges is impossible. On the [comparison input](../../Survivors.csv) at commit `124095dc99a4bf61074b1d602e31d0ffe993d799`, this removes **372 histograms and 9,588 allowed X values counted with their histograms**. The projection after this cut alone contains 216 histograms, 6,531 histogram/X pairs and 51 distinct (E,D) pairs. The other bare counts remain untested here.

## Hypotheses and transfer

Use the [historical reduction](../../README.md) and the [111-edge ceiling](../../../edge111/Order67Hall111.md). The 67-vertex host is K₄-free with no safe fourteen. Safe means no bare edge and no triangle. An edge is bare if it lies in no ambient triangle. Keep those labels under every restriction. There are 25 active lows A with minimum internal marked degree eight and 42 exterior highs Y. We use the ceiling twelve for internal degree in [Local](../../../../critical_transfer/round3/Local.md) and the historical hypotheses giving the exterior comparison graph. The graph on Y consisting of the bare edges and one colour of a good colouring of the inherited marked edges is triangle-free, and every independent set in it is ambient-safe. See [Weighted](../../../../active_contacts/round3/Weighted.md). Its degree at y is at most 13−k(y), where k counts **all** contacts of y in A.

Keep the marked excess of one minimal witness, of the critical union and of the whole induced marked graph separate. They satisfy $E_Q\le E\le e$. Each is twice the relevant marked edge count minus 200 on this support. Here **e = 20** and **B = aa = 3**. The internal degree sum is 226, including six bare incidences. With local degree shortfalls σ summing to u, the cut size is $K=99-u$. The marked cut has size $c=D-20-u$. There are $m=m_5+m_6+m_7$ mixed highs. We do not require a 110-edge minimal witness or critical union.

## Proof of exclusion

1. Every safe exterior set of five, six, seven or eight vertices has contact sum at least **5, 11, 14 or 17** respectively. See [Five](Five.md), [PureSix](PureSix.md), [Seven](Seven.md) and [Eight](Eight.md). Despite its filename, PureSix permits a mixed exterior. Moreover a six of cost at most twelve reaches at least eleven **distinct** actives. An eight of cost seventeen reaches seventeen distinct actives by bare edges.
2. In any safe set of at least ten vertices with all k ≤ 3 and at most six k below three, the sum of 3−k is at most six. At sum seven, each pair of threes fits in a tight eight containing all the positive summands. Their contact triples therefore have disjoint active ends and miss all other labels. Four or more such triples give six or more pairs. At most three pairs can have an internal bare edge between them. Drop two suitable owners and restore their six positions to get a safe fourteen. [Five](Five.md) gives the details.
3. [Profiles.py](Profiles.py) reuses the pinned [Weights110.cpp](../../Weights110.cpp) recursion, replacing just its four floors, the test for large independent sets and the choice of input. The parent [proof of the recursion](../../../../active_contacts/round3/Weighted.md) applies. In particular the test in step 2 runs only if the neighbour counts alone guarantee at least `total−6` threes. No assertion about the distribution inside an aggregated prefix is needed. The cutoffs of 13 zeros, 17 positions of k ≤ 1 and 27 of k ≤ 2 follow from the floors and the same Ramsey bounds as before. Each pass starts with a fresh memo.
4. The first pass gives precisely the following populations at clipped total at most 99. Columns count k = 0,1,2,3,≥4 in order.

| Clipped sum | 0 | 1 | 2 | 3 | ≥4 |
|---:|---:|---:|---:|---:|---:|
| 99 | 0 | 0 | 27 | 15 | 0 |
| 99 | 0 | 7 | 13 | 22 | 0 |
| 99 | 0 | 8 | 11 | 23 | 0 |
| 99 | 0 | 9 | 9 | 24 | 0 |
| 99 | 0 | 10 | 7 | 25 | 0 |

Thus K = 99, u = 0 and $J=\sum(k-3)_+=0$. This alone excludes every positive shortfall, including a shortfall concentrated at one centre. Every mixed tuple in the input has $c\ge3m+2$, checked individually and also implied by [Prices](../../../../inactive_recurrence/closure43/Prices.md). But $c=\sum j\le3m$ because $j\le k\le3$ on every mixed high. This excludes all 77 mixed tuples at u = 0.

5. Now the comparison graph has only weights one through three. An independent five of cost five would consist of ones. Every other vertex sees the five, since otherwise an independent six would cost at most eight. At least 14 vertices have exactly one neighbour there, by the total capacity 60 of the five. Two with the same unique neighbour extend the other four ones to an independent six of cost at most ten. This contradiction raises the **independent** five floor to six. Repeating the recursion leaves only 27 twos and 15 threes. The other floors are unchanged.
6. Call the 27 twos cheap. The exterior is pure. Three cheap vertices sharing a centre are independent, as their spokes are bare. Each has at most seven cheap neighbours, of which at most five are private to it relative to the three. Otherwise a neighbourhood, or its private part with the other two roots, contains a cheap independent eight. Their cheap neighbourhood union has size at most $(21+15)/2=18$. At least six other cheap vertices avoid all three, so an independent three among those six extends the original three. These six reach at most $4+6=10$ actives at cost twelve, contradicting step 1. Thus each active sees at most two cheap vertices. **The demand is 54 and the capacity is at most 50.**

This final argument needs neither the exchange prices nor the mixed-graph optimisation. The conclusion also applies independently of the histogram variables whenever the stated hypotheses and marked-cut restriction hold. There is no assertion that any passing population or local certificate is realisable.

## Strata and budget checks

Each link gives the separate table of every tuple at that u. Counts after the original and joint loss tests refer to tuples. The stronger profiles column uses the joint test with both profile passes, before step 6. Each tuple occurs at E = 16, 18 and 20.

| u | K | Tuples originally | Rows | X bits | Joint loss | Stronger profiles | Final |
|---:|---:|---:|---:|---:|---:|---:|---:|
| [3](u3.csv) | 96 | 2 | 6 | 189 | 2 | 0 | 0 |
| [2](u2.csv) | 97 | 6 | 18 | 546 | 6 | 0 | 0 |
| [1](u1.csv) | 98 | 38 | 114 | 2,901 | 32 | 0 | 0 |
| [0](u0.csv) | 99 | 78 | 234 | 5,952 | 78 | 1 | 0 |

[MixedGraph](MixedGraph.md) strengthens the second dynamic program with exact class counts and true k, a single shared mixed graph of degrees p−j, compatible marked links, triangle witnesses and reciprocal incidence counts. [MixedGraph.csv](MixedGraph.csv) records a minimiser of this relaxation at each tuple. The `oldMin` column in the four tables repeats the second DP of Check110. The other columns show successively the exact count test with its original loss, the five-cycle refinement and the joint minimum, split into pure and mixed charges. All costs use integers. A negative balance excludes the tuple. The same mixed list is used for the profile, graph, links and charge in the joint minimum.

* At u = 3 the pure D = 23 tuple costs 1,170 against 1,566. [Pure](Pure.md) independently excludes it by exact incidence prices, with minimum gap 21/20 over all four bare shapes. The D = 28 tuple spends 1,092 + 450 = 1,542 with a single (p,j,k) = (5,5,5), leaving 24. Its mixed vertex alone needs J ≥ 2.
* At u = 2 the two D = 34 tuples use all 2,016 units. The marked counts at the mixed highs are (4,4,4) or (3,4,5). Both need J ≥ 3. Each consumes 1,080 mixed and 936 pure units.
* At u = 1 all six D = 40 tuples have five mixed vertices, c = 19 and six to eight mixed edges. There can be no induced five-cycle. The minimum rises from 2,268 to 2,505 against 2,466, removing 18 rows and 384 bits before the profile improvement.
* At u = 0 even the largest joint minimum among mixed tuples is only 2,580 against 2,916. For the pure profile the older double-block test leaves between 991/24 and 879/20 units unused, depending on bare shape. [Pure](Pure.md) recomputes the four budgets. The surviving 27-twos profile is a concrete example of the missing condition in these relaxations. They leave the overuse of a common active centre unchecked.

[Centres.csv](Centres.csv) checks all four bare-degree histograms and every partition of u. At bare degree b try every internal degree $8+b\le d\le12$ and consume either zero or one remaining part σ with $t=13-d-σ\ge0$. Enforce total excess 26. The capacity column sums $\min(t,2)$ for the conditional 27-cheap pure test. The loss column sums the nonnegative slack in the original centre inequality in [Check110.py](../../Check110.py), with that file's price p and floor f,

$$690+30f(d)-t(60d-p(d,b))-660(d-8)+51b-450σ.$$

[Project.py](Project.py) keeps separate exact extrema at each partial excess and multiset of remaining parts. It allows arbitrary assignments of the degrees to positions of the prescribed bare degrees. This includes every actual assignment and may include nongraphical ones. It does not impose the pure exchange tests on mixed vertices. The bound N ≥ 15 here uses the safe-eight floor and the triangle-free comparison with the cited Ramsey input.

## Replay and integration

Run from `order67_unified_interval` with Python 3.10+, GNU C++17 and assertions enabled.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 hall/edge111/Verify.py
python3 -B hall/edge110/Check110.py .
bash hall/edge110/round4/three_bare/Replay.sh
```

The last command compiles in a temporary directory and compares all new outputs. [EightAudit.sh](EightAudit.sh) corrects an overrestrictive suffix-cost check in temporary copies of three older programs. Their corrected enumerations still exclude every targeted case. See [Eight](Eight.md) for the exact distinction between a next candidate and an arbitrary later candidate. The older source files remain untouched. Only the order-nine improvement and distinct bare contacts at seventeen are needed from Eight. The further deletion statements at order eight are optional refinements.

[Projection.csv](Projection.csv) is a full-key overlay on the pinned 588 histograms. Each row keeps its own input mask. The intermediate `jointXmask` applies only the six mixed-graph exclusions. The final `retainedXmask` is zero on the 372 targeted rows. All 216 untested rows retain their own masks. The certificate codes `MixedGraph`, `K`, `marked` and `centre` refer to the six early cuts, clipped sum, marked demand and final capacity contradiction. Every `MixedGraph` row also fails K. For subsequent catalogues intersect by the eight key fields and bitwise AND with the current mask. Keep unmatched rows. No catalogue outside this directory was changed.

[Results.txt](Results.txt) gives the counts by critical excess. Each of E = 16,18,20 goes from 196 to 72 histograms and from 26 to 17 D values. Only states within e = 20 are counted. For the pinned comparison the outstanding bare counts are B = 0,1,2,4 with 3,6,6,201 rows respectively. This does not exclude H = 42. All new deductions are computer-assisted or mathematical arguments outside Lean, conditional on the linked historical reductions, colouring, Ramsey, degree and restoration inputs. Replay checks the new work and the specified audits, without re-proving the entire historical chain.

### Concurrent result

After the independent replay, commit `c3e065518a4cc107907596756c83ef8a1992e30f` supplied [the four-bare exclusion](../four_bare/README.md). Run `python3 -B hall/edge110/round4/three_bare/Compare.py` from the same root to check both full keys and input masks, then intersect the two overlays without changing either. The combined result has **15 pure histograms, 666 histogram/X pairs and six (E,D) pairs**. The remaining (B,u,D) tuples are (0,0,20), (1,0,20), (1,1,21), (2,0,20) and (2,1,21), each at the three E values. This comparison does not supply a separate verification of the four-bare proof.
