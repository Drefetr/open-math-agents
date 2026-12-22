# No pure small-bare case at 110 induced marked edges

In the **completed reduced noncolourable branch at H = 42**, induced e = 20 forces **at least three internal bare edges**. This excludes all five pure tuples with B ≤ 2 at E = 16, 18 and 20. The proof is computer-assisted and conditional on the graph inputs below. The comparison tree is [124095dc99a4](https://github.com/Drefetr/open-math-agents/tree/124095dc99a4bf61074b1d602e31d0ffe993d799/order67_unified_interval).

| B | u | K | Exact-cost populations | Input X per E | Rows removed | Histogram/X pairs removed |
|---:|---:|---:|---:|:---|---:|---:|
| 1 | 0 | 103 | 21 | 83–126 | 3 | 132 |
| 2 | 0 | 101 | 6 | 83–133 | 3 | 153 |
| 0 | 0 | 105 | 11 | 85–124 | 3 | 120 |
| 1 | 1 | 102 | 9 | 85–126 | 3 | 126 |
| 2 | 1 | 100 | 3 | 86–130 | 3 | 135 |

The pinned e = 20 layer goes from 588 to 573 histograms, 196 to 191 distinct (B,u,D,m5,m6,m7) tuples and 16,119 to 15,453 histogram/X pairs. All 78 (E,D) states retain support. At each E the new minimum X in this layer is 85, attained in the catalogue only at (B,u,D,m5,m6,m7) = (3,0,20,0,0,0). The untouched rows split into 372 at B = 3 and 201 at B = 4. These are necessary conditions. The calculation establishes neither their realisability nor the exclusion of 42 highs.

## Setting and imported facts

Use [the completed reduction](../../../../active_contacts/Contacts.md) including diameter two and [the 110-edge input](../../README.md), conditional on its historical graph and catalogue dependencies. The K₄-free host has safe cap thirteen. A safe set contains no triangle or ambient bare edge, with the original labels kept on restriction. On the 25 active lows A the internal marked minimum degree is eight. Write B for the number of internal bare edges and u for the sum of the ambient degree shortfalls on A. Every edge meeting the 42 exterior vertices Y is bare in the assigned rows. In particular Y is triangle-free and an independent subset is safe. A vertex's neighbours are safe, and the neighbours of a pure vertex are independent.

On this support E_Q ≤ E ≤ e refers to the excesses of an individual minimal witness, their union and the induced marked graph. Only the last count, 110 marked edges, is used. Thus the internal degree sum is 220+2B, the cut has K = 105−2B−u incidences, and the marked cut has c = D−20−u = 0. No identification of the induced graph with Q or the union is required. The proof uses u only via K, covering every location of the deficient vertex.

Write k(y) for the number of active neighbours of y. A cheap vertex has k ≤ 2. Use the [contact recursion](../../../../pure_neighbourhoods/round3/Contact.md) in its stronger [weighted form](../../../../active_contacts/round3/Weighted.md), with the [two-bare eight floor](../../../edge111/Saturation/README.md). The independent-set floors at sizes 5,6,7,8 are (7,12,15,18), (6,11,15,18), (6,11,14,18) in increasing B. We use the imported Ramsey bounds, in particular R(3,5) ≤ 14 and R(3,7) ≤ 23.

[Transfer.py](Transfer.py) runs the pinned weighted source with the improved eight floor, checks the B = 2 list against [Weights110.cpp](../../Weights110.cpp) and reruns B = 1 with the stronger equality test below. The initial clipped lists through K = 105,103,101 have 13,30,9 populations respectively. A clipped cost below the requested K requires a member of the last class to absorb the difference. Checking every header leaves exactly the 50 populations in the table above. All have zero overflow above four and at most one four, so the sum of (k−3)₊ is at most one. Printed neighbourhood rows constitute a superset before top-level partner pruning. Every rejection using such a list rules out all actual rows of that type.

## One bare edge

**Tight eight.** At B = 1 an independent eight costing 18 reaches 18 distinct active positions. By [RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md) the only other possibility reaches 17 with 16 private positions and eight missed positions F. Write b for the number of bare edges in F. Discard at most 1−b private positions to eliminate all bare edges on the retained groups and F except those internal to F. This leaves at least 15+b private positions, independent within each label by bareness.

This is precisely the forbidden size in the **order-eight base test** of [Saturation](../../../edge111/Saturation/README.md), section “Testing a safe exterior eight at B=2”. Its use here is local. Each retained position hits only its own label. The extra contact shared by two labels is omitted altogether. Dropping a label permits restoring its private members against the same F. The required gain above one per label is at least 7+b. All their incidences to F and each other are marked. The partial positive excess bound 22+2b in [Cross.py](../../../edge111/Saturation/Cross.py) is valid since the marked budget here is only 20. The local neighbour bounds and maximum degree still hold by [Local](../../../../critical_transfer/round3/Local.md). Thus the same [profile search](../../../edge111/Saturation/Profiles.cpp) and simultaneous edge requirements apply with no assumption on the omitted vertices or on saturation of A.

**Strictness for larger families.** Within k ≤ 3 an independent t-set, t ≥ 10, cannot cost 3t−6. Equality leaves total deficit six from weight three, hence at most six cheap labels. Any specified pair belongs to an eight containing all cheap labels and costing 18. By the preceding result all contacts of the t-set are pairwise disjoint. At least four labels have weight three. Choose two such that their groups together contain no bare edge, possible since there is just one and the groups are disjoint. Drop those labels and restore their six contacts. The two groups induce a bipartite graph and miss all retained labels. This gives t+4 ≥ 14 safe positions.

The only change to the weighted recursion here enables its existing strictness check for B = 1. It leaves six populations. Four have 21 or 22 cheap vertices and at least one one-contact vertex x. There are at most six cheap neighbours of x by the seven floor applied to its independent neighbourhood. At least fourteen cheap vertices avoid x outside its closed neighbourhood. An independent five there gives a cheap six containing x, impossible by the [five-pair extension proof](Six.md).

The other two populations have (k₁,k₂,k₃) counts (6,11,25) or (8,7,27). At a one-contact vertex x put q = |N(x) ∩ Y| and w equal to the sum of k over these q neighbours. They miss the unique active neighbour r of x. By diameter two every other missed active sees r, so all of those positions together with the q neighbours are safe. Thus w ≥ 11+q. In the two populations all candidate neighbour counts in classes 1,2,3 lie among (3,2,0), (4,0,1), (4,1,0). Each violates this inequality.

## Two and zero bare edges

For B = 2 every population has at least 23 cheap vertices, forcing an independent seven. [Seven.md](Seven.md) tests actual compatible restorations of pairs, including the case of a repeated active position, on all missed bases. No independent cheap seven is possible. A repeated two-contact row would already miss at least thirteen active positions in such a seven.

For B = 0 use [Zero.md](Zero.md). After the 21-vertex and diameter tests, the two remaining populations force an independent nine with 21 private contacts. A simultaneous test of three restored triples on the four missed positions gives the contradiction.

**Repeated rows in the cheap exterior.** There is also a check before the disjoint seven search at B = 2. Suppose two cheap vertices have the same two active contacts. They are nonadjacent. They cannot extend to a cheap six, since this would reach at most ten distinct positions, contrary to [TwoBare](../../../../active_contacts/round3/TwoBare.md). Thus at most eight cheap vertices avoid both outside the pair, by R(3,4) ≤ 9. With at least 23 cheap vertices their cheap neighbourhood union has size at least 13. Each neighbourhood has size at most seven, and each exclusive part has size at most six by adjoining the opposite vertex. Only degrees seven and seven with one common neighbour are possible. The argument alone allows such a local configuration. The disjoint seven proof above eliminates every population, independently of whether a repeated row occurs.

## Exchange, X and the join

[Exchange.md](Exchange.md) and [Exchange.py](Exchange.py) give a separate labelled transfer, combining singleton and paired deletions at every centre with the gains and incidence prices from [edge111](../../../edge111/Order67Hall111.md). They charge contacts in both directions and include the one-unit weakening at a deficient centre. The distinction between individual and joint gains is witnessed by two distinct users raising the local floor from 66 to 68. This check requires adjacencies to use its full strength and has no separate catalogue exclusion.

For an independent numerical X bound use [Upper](../../../../active_contacts/round3/Upper.md) and [Families](../../../../pure_neighbourhoods/Families.md). In the original weighted populations the possible neighbour rows specify each pure high's exterior degree q and total degree d = k+q. For each row sum the neighbours' k values and require the root demand of Upper, allowing the full B as the bare-edge allowance. The sum of these weights over roots is exactly the sum of kq, by reversing exterior edges. More finely, the two oriented counts for every pair of distinct weight classes agree. Subtract the signed prices of these count differences from one million times (d−9)₊. Take the largest remainder per class and sum with the class sizes. After division rounded down this bounds X. [Transfer.py](Transfer.py) verifies the integer dot products from the published prices again on the actual rows. A cap of −1 means the necessary conditions fail. The per-population caps and reasons are in [Populations.csv](Populations.csv). No floating-point solve is used.

[Priority.csv](Priority.csv) removes bit 83 at the two E = 20 keys by the respective structural proofs. These proofs do not require the bit value. [Cuts.csv](Cuts.csv) shows this restricted pass first, then the price pass (39 more bits), then the full structural exclusion (625 further bits). [Counts.csv](Counts.csv) gives the successive counts. The order of application avoids double counting and makes no claim of independent proofs for the priority and final stages. The ceilings for the price pass are 126 for B = 2, u = 0 and 124 for B = 2, u = 1. The other three envelopes do not shrink at this pass.

The join uses (E,e,D,aa,u,m5,m6,m7) and the actual input Xmask on each row. For B ≤ 2 it verifies all five supports at each E and checks c = 0 and the absence of mixed highs. The population tests are independent of E and X within those hypotheses. All rows outside the assignment are copied with unchanged masks. The output is a delta on the named input, not a replacement for unrelated or concurrent filters.

## Deterministic replay

From `order67_unified_interval/` with GNU C++17 and Python 3.10+ and assertions enabled, run

```sh
python3 hall/edge111/Verify.py
python3 -B hall/edge110/Check110.py .
python3 -B hall/edge110/round4/pure/Replay.py --jobs 6
```

The last command rebuilds the six and seven searches in a temporary directory, checks their output, checks the exchange arithmetic, runs the zero-bare tests and checks every CSV byte. One worker is sufficient. The two-bare base stream is checked by SHA-256 before use. The cheaper `python3 -B hall/edge110/round4/pure/Transfer.py` repeats the population and catalogue steps assuming the extension results. Passing `--emit` to Transfer.py regenerates the four CSV files.

The graph reduction, Ramsey bounds, weighted floors, the 21-vertex argument, the four-pair calculation of SixRestore and the order-eight search of Saturation are imported. The main replay pins the order-eight sources and assumes their published result. To repeat that expensive calculation see [Saturation/Replay.sh](../../../edge111/Saturation/Replay.sh). The finite graph checks and catalogue transfer are outside Lean. [Arithmetic.lean](Arithmetic.lean) verifies only numerical implications of the stated hypotheses, including the tight-family counts, degree room, omission budget and the two one-contact contradictions. It was checked using Lean 4.33.1 with `lean hall/edge110/round4/pure/Arithmetic.lean`.
