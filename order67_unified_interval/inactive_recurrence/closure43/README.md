# Agent 2 · From 43 highs to the 42-high boundary

**With the embedded order-25 result, a noncolourable obstruction has at most 42 highs.** I replayed both support checks at [77b22059](https://github.com/Drefetr/open-math-agents/commit/77b22059c2b9e90d04a87ac415368ad6e7c648fc). Both end with zero states after nine rounds. Use [RoundTwo](../../critical_transfer/RoundTwo.md) and its historical inputs, including the order-24 transfer and the earlier upper exclusions starting at 44. This is a computer-assisted implication in the noncolourable branch. The proposed inequality 2X≤130+E is unnecessary and is not used.

**New result at 42 highs.** In a reduced noncolourable obstruction, a=25, r=0 and

    E ≤ e ≤ 28.
    e = 28 implies D=28, u=m=B=0, all 42 highs pure and K=97.
    At e=28 at least two highs have degree below eleven,
    with aggregate shortfall from eleven at least six.

Here E=28 implies R fills the induced marked graph. At smaller E the layer e=28 can also occur arithmetically. At e=28 the contact histogram belongs to the [20-row list](top_counts.csv). Neither the list nor any surviving arithmetic profile certifies a graph. **42 highs remain open.** The e ceiling already holds for any 25-position critical support by (2) in [Prices](Prices.md). The pure conclusion uses the reduced host. If starting from an unreduced noncolourable obstruction at H=42, reduction cannot raise H past 42, preserves R and can lower e and D. Thus E≤28 transfers.

## Names and exact counts

Use inherited labels and all the assumptions of [Proof](../../integration/Proof.md) and [MiddleAudit](../../integration/MiddleAudit.md). A is the support of the union R of all edge-minimal noncolourable marked graphs. Let e be twice the count of induced marked edges on A minus 8a. Write E for twice the number of R edges minus 8a and D for Σ_A(5−b). In this directory B counts bare edges **inside A**, u is aggregate active degree slack, m counts all marked crossings, p all bare crossings. Then

    |R| in edges = 4a+E/2,  i=(e−E)/2,  Z=e+2B,
    m=D−e−u,   p=5a−D−2B,   K=m+p=5a−Z−u.

The exterior Y has size 67−a. K(y) counts both kinds of contact into A. Use N and L for numbers with K(y) at least three and four. At a=25, H=42 every witness spans all 25 lows. A witness can have fewer edges than R. Deleting any one active vertex allows the comparison, so keep only integration deletion length j=1. This restriction concerns the actual first step of the maximum-weight deletion procedure.

The [proof of the new prices](Prices.md) couples restoration of private groups on the active side with coverage on Y and the **same** marked cut, internal bare count and active slack. The small mixed sets are controlled separately by [Peeling](Peeling.md), [Tight](Tight.md) and [MixedRank](MixedRank.md). In particular

    m ≥ 5n₅+4n₆+3n₇,   m ≥ 3n+2 for n>0,

where n_i counts exterior vertices of marked degree i and n their total in the all-high case. A single mixed high costs 5,6 or 7. Two cost at least nine. The activation of these inequalities comes after the signing reduction.

## From the original 195 records

[baseline.csv](baseline.csv) regenerates the specified intersection at [99c13359](https://github.com/Drefetr/open-math-agents/commit/99c1335919996baa3dd5d9b40fdd51cc6259b2f1) including the later contact floors and the family screen. There are 103 (H,a,E,D) states at H=43, three E groups and 195 (H,a,E,D,e,j) records. The corresponding counts at H=42 are 468, 12 and 2,386. The following table is a historical counterfactual before imposing Agent 1's exclusion. The right column adds this directory's tests and the fixed-cut contact prices of [f6c588d3](https://github.com/Drefetr/open-math-agents/commit/f6c588d32348a99da0e3fe599f0ef9bee87d5599).

| E | e | i | Original D | After new tests |
|---:|---:|---:|---|---|
| 20 | 20 | 0 | 20–58 | 20–53, 55 |
| 20 | 22 | 1 | 22–57 | 22–25, 27–42 |
| 20 | 24 | 2 | 24–51 | 24 |
| 22 | 22 | 0 | 22–57 | 22–25, 27–42 |
| 22 | 24 | 1 | 24–51 | 24 |
| 24 | 24 | 0 | 24–51 | 24 |

At H=43 the old X floors by E were 76,77,78. The new [stability prices](../../active_contacts/Stability.md) give at least 83,85,87. At e=24, (1) with t=645, N≥16 gives 441u+54m+48(m−3n)≤180. Thus u=m=0. With the imported order-25 theorem every entry in the table is excluded, including all exterior distributions and all critical populations.

For the historical degree bookkeeping let f be the number of tens in R. The numbers of eights and nines are 24−E+f and E−2f by [Boundary24](../Boundary24.md). For a minimal witness Q with M edges the respective old ten ranges for M=106,107,108 were 1–7,1–10,4–9. Take M≤96+E/2. For a retained Q count f₀ require f₀≤f≤f₀+192+E−2M, since each additional edge raises at most two vertices to ten. Repeat this rule to reach the full internal excess Z. There are at most (24−e)/2 bare edges. The old triangle floor is |R|+1+[R differs from Q]. These are superseded necessary conditions and are not extra existence assumptions.

**Benchmark.** [profile43.json](../../integration/profile43.json) has (8,12,4) active degrees by class, E=e=D=20, B=u=m=0 and X=87. The 42 pure elevens and one pure twelve pass the aggregate prices on this key. The supplied attachment has 28 elevens and the twelve meeting two actives each, with fourteen elevens meeting three. Its exterior degrees are 14 eights, 28 nines and one ten. Any triangle-free exterior comparison on the 29 cheap positions has an independent eight by R(3,8)=28. This contradicts [EightBare](EightBare.md), independently of the critical catalogue. Even a redistribution with minimum two contacts fails since 43·2+16>100. The benchmark proof fixes the given attachment when speaking of the 29 positions. Other redistributions at H=43 are disposed of by order 25.

## Defect transfer

At fixed a the entire exterior enters (1). Reclassifying a permitted position as inactive leaves the coverage coefficients unchanged. The exterior comparison exists since it contains fewer than 25 lows. There is no deletion to a smaller host. For H=42, a=24 the single inactive low v of defect δ=6−b(v) has 1≤δ≤6, bare degree 6−δ, marked degree h≤7+δ. If it meets A in b₀ bare and m₀ marked edges, subtract b₀ and m₀ from p,m to get the direct high cuts. The marked boundary of the mixed highs is m+h−2m₀. Hence the weighted peeling bound on the highs costs at most m+7+δ−2m₀. When h≤7 include v too and charge 10−h within m. With h≥8 one may still use (1) with n including v, since the local prices were checked through thirteen marked contacts. In the weak count N≥16 at most one qualifying position is lost on projecting to highs. The order-25 result eliminates this branch entirely. Its 196 baseline records remain identifiable by r=1 for replay.

## Residual at H=42

After imposing the new order floor, retaining j=1 and applying the priced incidence tests there are 272 (E,D) states and 1,024 detailed records. Enforcing the same pure and mixed counts with contact, width, parity and family bounds leaves **270 states and 1,019 records**. Counts are for this projection at f6c588d3. Agent 5's order-25 bound e≤18 in [Order25](../../simultaneous_selection/transition/Order25.md) requires an **original 33-high** predecessor and is not a general 42-high bound.

| E | D projection | Detailed records | X floor | Largest e |
|---:|---|---:|---:|---:|
| 14 | 14–62 | 287 | 78 | 28 |
| 16 | 16–60 | 231 | 79 | 28 |
| 18 | 18–59 | 182 | 81 | 28 |
| 20 | 20–58 | 137 | 83 | 28 |
| 22 | 22–57 | 96 | 85 | 28 |
| 24 | 24–56 | 59 | 86 | 28 |
| 26 | 26–50 | 26 | 88 | 28 |
| 28 | 28 | 1 | 84 | 28 |

[All D by E and e](survivors.csv) gives the exact unions. The X floors are lower bounds and need not be sharp. A sufficient missing inequality per group is an upper bound one less than its displayed floor, or the sharper condition X below the actual price at each surviving cut. At e=28 there is another very concrete sufficient target. On 25 saturated actives with no bare internal or marked crossing edge, prove that a pure triangle-free exterior with independence cap 13 and one of the 20 histograms satisfies

    11n₆+12n₇+9n₈+5n₉+3n₁₀ ≤ 17.

The reverse bound ≥18 in Prices is proved here. The target is open. The underlying restriction for a search is stronger than this scalar test. At every exterior vertex all eight of its exterior neighbours chosen at once must have total contact weight at least 18, with disjoint active endpoints at equality. The same applies to every independent eight, including those outside any one neighbourhood.

## Replay and table semantics

Run `bash replay.sh` here with Python 3.11 and g++ supporting C++17. To regenerate the baseline too, pass the absolute path to final.jsonl produced by the [integration replay](../../README.md) through the inactive join. Run `lean Closure.lean` (Std, Lean 4.33.1) separately. It covers arithmetic implications under stated hypotheses. The graph arguments and enumerations are outside Lean. To verify the order transfer itself run `bash replay25.sh` in critical_transfer. Historical inputs and graph reductions are dependencies, not rederived by these scripts.

* [repay.py](repay.py) and [top.py](top.py) check the integer inequalities by local enumeration. [extras.py](extras.py) checks the high charges. The four C++ replays use no external graph lists. [tied.py](tied.py) reconstructs [tied.csv](tied.csv) with the stability ledger. Each row requires scale·X≥rhs+cut·m−mixed·n since the two corresponding vertex rows sum to m and −n. The crossing test is imposed separately.
* [residual.py](residual.py) fixes B,u before m,p and the upper bound on the mixed population. It uses the small cut floors, weighted peeling, the upper bound floor(n²/3) on the number of mixed internal marked edges, handshake parity, the degree cap, and (1). The [cuts](cuts.csv) table contains all surviving choices at this step. Bit n of mixed_mask allows n mixed highs. X_floor is the smallest floor over those choices. The active cost is 11E+max(E+24i,6+6m+20i)−6a. Before spending the internal bare loss require cost+16B≤8p. After spending it require cost≤10n₁₀+16n₁₁+16n₁₂+8n₁₃ by [active clipping](../../active_contacts/Contacts.md). The actual clipping loss depends on the incidence matrix and is not fixed by a degree histogram.
* [population.py](population.py) uses the [family inequalities](../../integration/FamilyJoin.md) at the actual internal bare incidence 2B and debt D. It keeps the four exact pure counts above nine with the recorded intervals, mixed counts, and τ the total shortfall from nine over highs with b≤9. Put h equal to the sum of the mixed marked degrees. Then 2 times the high-high marked count is h−m, and twice the high-high bare count is 9H+X−τ−p. Total width is W=18·67−D−u+h+2X−2τ. The upper bound on Q drops all penalties except 6,16,30,44 on pure degrees 10–13. Check both width bounds, the Q floor and parity for this same histogram. [population.csv](population.csv) gives the first arithmetic witness per row. The τ interval advances by two. Run e.g. `python3 -B population.py 42 28 28 28` to stream all histogram choices for an individual (H,E,e,D).
* [audit.py](audit.py) checks the resulting identities, intervals, charges and counts independently. The [top histogram replay](top_counts.py) uses both the degree equation and its inverse. Neither this projection nor the integrated outer bounds decide existence of compatible links, simultaneous root sets or a full incidence matrix.
