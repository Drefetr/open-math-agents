# Terminal partner prices on one population

**Current joint result.** After the [omission exclusion](Omission.md) the reduced interval is 34–42, with 6,616 states. Reduced noncolourable hosts in the interval require X≥77. The extremal projection at 77 has only **35 states, 15 groups and 92 records**. In particular H is between 34 and 38, r=0, E is in {44,46,48,52} and D−e≤7. Thus at most one high is mixed. The alternative X=78 still requires r=0 and D−e≤9. At both values j≥2, so there is at least one single-active deletion leaving a noncolourable marked graph. No transfer of these X bounds to an unsigned predecessor is asserted.

## Dependency ledger and counts

| Stage | (H,a,E,D) | (H,a,E) | (H,a,E,D,e,j) | Reference |
|---|---:|---:|---:|---|
| Round one | 17,415 | 692 | 147,876 | 99c1335919996baa3dd5d9b40fdd51cc6259b2f1 |
| First joint projection | 6,942 | 421 | 43,332 | [JointProof](JointProof.md), 0510b76c2453d2f5c58ff32c674f0f25892ee9f2 |
| Original-33 and E=16 tests | 6,942 | 421 | 43,332 | [Pair33](Pair33.md), new inputs at 6c171acffd40dab3e7386ef6c07be2037ed75b9c |
| Terminal partners on groups | 6,788 | 405 | 42,286 | [Partners](../active_contacts/Partners.md), 633eab1fab1bcd84d98f70d8cc7aa8884dc08b36 |
| Terminal partners on a common population | 6,641 | 402 | 40,884 | [Terminal.py](Terminal.py) and [Terminal.inc](Terminal.inc) |
| Completed 33-high width and transition cuts | 6,622 | 400 | 40,852 | [Transport](Transport.md), 8c98f7f91f912baa73310b9652a2a82e3fada896 |
| Simultaneous omissions | **6,616** | **399** | **40,846** | [Omission](Omission.md), 46d23a1dc13f8a37a2a4fa97fbe9fdae568ff60b |

[Normalisation and the common endpoint bound](TwoEnds.md) at specialist revision d8160cd7b59efa1a783faa8129caca6419976194 change the origin join from 165 to 141 triples and from 255 to 225 successor states. The 6,616 reduced states are unchanged. The integration before this join is at 77b1f5e6a91e2e70477b23189091b8540ef4624e.

Repricing the partner constraints eliminates another 147 states and 1,402 records, including all of (H,a,E)=(36,29,38),(37,28,38),(37,28,42). At H=34 the excess ceiling is now 48. At X=77 the group (37,30,46) disappears. The [latest records](Latest.csv.gz) use the exact schema of Residual.csv.gz described in JointProof, with freshly computed populations, masks and maxima. [Endpoint.csv](Endpoint.csv) and [Breakdown.csv](Breakdown.csv) supersede the earlier strata and groups. In these summaries from33 counts states having a record in the given row among [minimum-positive routes](Transport.csv.gz). In the fixed-X rows this need not be the same X as on that route. The original33_route summary takes X bounds from the reduced records. Use [Transport.csv](Transport.csv) for the separate projection with origin requirements. The completed-host width filter then removes 19 states in 32 records at H=33. The independent omission check discharges all six left there. No partner line here applies below E=38. All routes have E≤22.

## Verification

Use the [base software and historical inputs](JointProof.md). From this integration directory in an LF checkout run

```bash
bash Complete.sh --all /tmp/order67-terminal
```

The wrapper calls [Complete33.sh](Complete33.sh), adds the transition, omission, normalisation, shared-support and endpoint tests, runs both partner replays against the pinned 0510b76 archive and checks the integration layer. The group pass verifies 8,309 local costs, 243 prices and 14 parity prices. The new search regenerates 1,705 specialised lines, using exact integers. [TerminalInputs.sha256](TerminalInputs.sha256) extends [PairInputs.sha256](PairInputs.sha256) and [JointInputs.sha256](JointInputs.sha256). The generated partner.lines SHA-256 is checked in Terminal.py. Use `--full` to rebuild integration layers from existing specialist results, or `--cached` to check all layer hashes and repeat all three final integer searches on a previous work directory. To repeat only the terminal search after a full run use `python3 -B Terminal.py /tmp/order67-terminal --cached`. Remove the last flag to regenerate the prices. All output tables are compared after decompression where appropriate.

## From partner costs to inequalities

The witness deletion, terminal cost and transitivity arguments are [given here](../active_contacts/Partners.md). A common vertex lies in every minimal witness. For E≤42 such a vertex exists. After any first deletion the terminal partner guarantee is three through E=44 and one through E=50. For a fixed first deletion take all eligible partners, with costs L bounded above by F. When F is less than the threshold w, each contributes a deficit of at least w−F. The scaled multiplier paid for each partner is at least scale divided by the number of eligible partners for **that same first deletion**. This proves the summed inequality used for pricing.

Use all 257 price vectors on the same active order, allowing E=38,40,…,52 whenever the hypotheses hold. The search conditions each price as follows.

1. Rebuild every tight row at the target E, only for 28≤a≤32, E in {44,46}, zero cut and no common vertex. The separate selected-pair row applies only at a=31 or 32, E=D=52, zero cut and no common vertex. Solo and oneRoot require a common vertex. Require every all or out deletion size to meet the target hitting bound. A three-partner row requires E≤44 and a one-partner row E≤50.
2. The starO row requires c≤11 by SmallCut and Eleven. The actual summed maxC and pureCase rows equal −c and −(r+m). The exact gap is D−E. At c=0 all exterior vertices are pure. With X even, 13a+9H+X is odd. Hence at least one active vertex has degree below thirteen or some exterior pure vertex has degree below nine. Use odd≥1 only in this case, otherwise charge zero. The specific fixed right sides from the seven earlier groups are never transferred.
3. Rebuild the signed column residuals at scale 10¹⁸ as in JointProof. Evaluate the state term at the target E, D and its tabulated deletion loss, paying the exact high and cut coefficients. The generator checks independence of the remaining constant from D. For the vertex block take the nonnegative gap below the per-vertex allowance. Charge its minimum on A, I, mixed highs and pure highs separately, splitting pure highs into ≤9,10,11,12,13. These are actual populations in the same integer test.
4. After subtracting the active minimum, take in order the largest integral nonnegative rates affordable separately on 13−d, q−k and h−q, where q counts marked contacts in A. At each step use the minimum remaining gap divided by the positive local count, rounded down, then subtract payments before proceeding. The totals are u, e−E and c. For large pure vertices, after subtracting their degree-specific minimum, include the nonnegative improvement in every weighted deletion charge at the target E. Divide the remaining allowance by the active contact count p for p>0 and take the minimum rounded down. The result is a rate on rich. This is nonnegative, so the minimum feasible rich at the chosen population still suffices.
5. Keep both common-vertex and no-common-vertex branches for E>42. All applicable inequalities in **one** branch must pass on a common assignment. The same branch is used for all prices. For the early bound replace every pure gap by the smallest of the five. A test may be skipped if even the largest gap and 5a rich contacts cost at most 77 units. This uses X≥77 from the separate specialist intersection. The final check uses the actual five counts. The cost of a mixed vertex uses one minimum across its types, preserving the same-m dominance argument of Fibre.cpp. The temporary C++ specialisation is generated solely from the pinned source and Terminal.inc. It uses signed 128-bit products, with coefficients bounded by 10³⁰ and population counts at most 67. The deletion loss factor is below 10⁵.

## Extremal targets and remaining proof obligations

| H at X=77 | Possible E |
|---:|---|
|34|44, 46, 48|
|35, 36|44, 46, 48, 52|
|37|44, 52|
|38|44, 46|

A uniform upper cap of 76 on these **15 groups** would exclude equality. For 77 and 78 together it would suffice to prove that r=0 and 34≤H≤38 force either E outside the four listed values or D−e≥10 whenever X≤78. For X=77 alone the corresponding cut-off is 8. These are targets, not verified inequalities. The sufficient caps by stratum use only its minimum X. At 42 highs a sufficient linear cap is X≤61+E. The [33-origin support bound](Transport.md) suggests targeting the opposite inequality X≤78+3r+m for one successor.

[Terminal.lean](Terminal.lean) checks weighted, alternatives and even_target in Erdos151.Order67.Integration.Terminal. The axiom sets lie in propext, Classical.choice and Quot.sound. Together with the four [paired-sign arithmetic implications](Pair33.lean), the three [omission implications](Omission.lean) and the three [common endpoint implications](TwoEnds.lean), these bring the round-two integration checks to 31. The graph correspondence, terminal partner existence, price generation, finite catalogue and the complete theorem remain outside those Lean results. The tests decide a projection. They still allow mutually incompatible allocations of individual vertex columns, links, peeling steps and neighbourhood membership. In particular neither one of these assignments nor the absence of a better bound is evidence of graph existence.
