# One inactive low and the induced ceiling on 25 active vertices

**Conditional result.** In the completed reduced noncolourable branch with $H=41$ and $a=25$, the induced marked graph has **exactly 109 edges**. Every minimal witness and the critical union have this same edge set. The proof also works for $34\le H\le40$ on the same active order. In particular no number from two to eight of inactive lows suffices at induced $e=20$ there. The proof does not require a pure exterior.

At $H=41$ the 195 live records become **33**, and the 5,541 record and $X$ pairs become **951**. All remaining records have $E=e=18$. This is a ceiling and a projection of necessary conditions. **$H=41$ also allows $a=26$**, where all 1,805 records of the comparison input are untouched. The high count remains open. No original signing or predecessor is tested here. In particular original $H_0=33$ and reduced $H=34$ refer to different hosts.

## Scope and inputs

The comparison revision is [96ac27ea986b23e75eeb0a1afb66978af37bc26c](https://github.com/Drefetr/open-math-agents/tree/96ac27ea986b23e75eeb0a1afb66978af37bc26c/order67_unified_interval). [Inputs.sha256](Inputs.sha256) pins the main statements, data and computational inputs. There are additional local source pins in the checkers. Read the [round-four ledger](../../../../integration/round4/Dependencies.md), [assignment transfer](../../../../integration/round4/Reprice.md) and [order-25 witness floor](../../../../critical_transfer/round4/README.md). The later [endpoint note](../../../../path_boundary/Endpoint42.md) concerns $H=42$. No conclusion on its 109-edge populations enters this proof.

Assume the historical order-67, $K_4$-free, maximum-degree-13 host without a safe fourteen. Safety excludes triangles and ambient bare edges. Preserve the ambient labels. We work **after** the historical reduction, with diameter two, no nonempty signing giving both signs on every touched triangle, noncolourability of the marked graph and active support $A$ of order 25. Its internal marked minimum degree is eight. These are hypotheses here. The transfer to an unreduced graph would require the earlier reduction.

The exterior $Y$ contains $H$ highs and $42-H$ inactive lows. Its inherited marked graph admits a good red-blue colouring, even after adding two actives. A minimal obstruction would require at least 25 lows by the [order floor](../../../../critical_transfer/round3/README.md), while there are at most ten here. Bare edges and either marked colour give a triangle-free comparison in which independent sets are safe. This is the only comparison needed for the ordinary weights and prices. [Three](Three.md) prescribes a safe triple, and [Hall](Hall.md) prescribes the edges needed for an enlarged unhit set.

## Proof

For an individual witness $Q$ use $E_Q=2|E(Q)|-8|V(Q)|$. The order floor forces every witness to span $A$. The critical-union and induced marked excesses $E,e$ therefore satisfy
$$
 18\le E_Q\le E\le e\le22.
$$
The lower bound is the [109-edge theorem](../../../../critical_transfer/round4/README.md) and the upper bound the [25-set ceiling](../../../../critical_transfer/round3/README.md). The [union transfer](../../../../critical_transfer/round4/Transfer.md) explains why a witness test at 110 would be insufficient. At $e=20,E=18$ there is a spanning 109-edge witness and one extra induced marked edge. At $e=E=20$ there can initially be one 110-edge witness or a union of multiple 109-edge witnesses with different singleton omissions. All exclusions below use **induced** counts, including every such possibility.

Let $B=aa$ count internal bare edges, $u$ sum ambient deficits on $A$, $D$ be the record parameter and $k_y,t_y$ the total and marked contacts of $y$ into $A$. Write
$$
 Z=e+2B,\quad K=\sum k_y=125-Z-u,\quad c=\sum t_y=D-e-u.
$$

1. [Hall](Hall.md) proves $1320Z+900u+150N+39c\le39540$ with $N$ the number of $k_y\ge3$. Its local check does not assume any upper bound on $B$. Hence $Z\le28$ by parity. At $Z=28$ and $B\le4$ the restored eight forces $N\ge15$. The remaining budget forces $u=0,c\le8$. By [SmallCut](../../../../simultaneous_selection/transition/SmallCut.md) and positivity at an inactive low there is then one positive exterior position with at least five marked contacts. Its individual price already contradicts the budget. This disposes of $B\ge4$ at $e=20$ and $B\ge3$ at $e=22$.
2. For $e=22$ and $B=0,1,2$, the respective minima $104,102,100$ for $K$ in [Transfer25](../../../../integration/round4/Transfer25.md) exceed $103-2B$. In combination with step 1 this also removes the higher induced layer below 41 highs. At 41 the comparison had already removed it.
3. For $e=20$, [Small](Small.md) excludes $B\le2$. At a marked private contact one can enlarge the missed base, or use equality to force a bare spoke. At a one-contact root the pre-pruning neighbourhood list also contains the ambient exterior row. The 52 weighted populations all fail. [Three](Three.md) excludes $B=3$. The sharp weight recursion leaves only 27 twos and 15 threes. Prescribing a comparison after choosing a common active neighbour forces 54 cheap incidences into at most 50 slots.
4. Consequently $e=18$. Every witness, its union and the induced marked graph have 109 edges and coincide by containment. In particular the witness is unique as an edge set. This gives no realisation of the residual layer.

[Four](Four.md) gives an independent signing proof for $B=4$ at $H=41$ with the old price. It first requires two large marked degrees in the exterior. Its weaker conclusion for lower $H$ is superseded by Hall. [Placement](Placement.md) separately prices a shared low at all 25 centres, with arbitrary mixed-high decompositions. Neither supplementary argument is required for the universal bound.

## Exceptional types and actual input

The cut minima for $B=0,1,2$ imply $u\le1$ at $e=20$. Before the final contact recursion, the earlier $N\ge15$ and $1170+450u\le6570-1218B$ give $u\le3$ at $B=3$ and $u\le1$ at $B=4$. These earlier inequalities are justified with the exceptional degrees in [Reprice](../../../../integration/round4/Reprice.md). They are not assumptions of the new Hall calculation. In particular no all-high constraint such as $c\ge3m+2$ is imposed on the whole cut when the inactive low can have marked degree eight or more.

Here $X$ sums the positive part of ambient degree minus nine on pure highs only. The low never contributes. At 41 highs after the witness floor, the live $e=20$ support counts are as follows. The cut extrema are for orientation only. [Ranges.csv](Ranges.csv) lists sets by $E,B,u$ including the pre-floor rows. Use [Supports.csv.gz](Supports.csv.gz) for joint values and exact masks.

| $B$ | $u$ present | $K$ | $c$ extrema | Supports | Support and $X$ pairs | Left |
|---:|---|---|---|---:|---:|---:|
| 0 | 0,1 | 105,104 | 16–33 | 240 | 3,764 | 0 |
| 1 | 0,1 | 103,102 | 16–33 | 240 | 3,764 | 0 |
| 2 | 0,1 | 101,100 | 16–33 | 240 | 3,773 | 0 |
| 3 | 0,1,2 | 99,98,97 | 5–33 | 420 | 8,204 | 0 |
| 4 | 0 | 97 | 16–21 | 16 | 361 | 0 |

The 2,430 possible low stars cover total degrees 6 through 13, marked degrees 5 through 13, both active contact labels, both labels toward mixed highs, and bare neighbours among pure highs. [Cases.csv.gz](Cases.csv.gz) covers all 1,681,560 combinations with the 692 distinct input geometries before the floor. See [Placement](Placement.md) for the two-stage join and prices.

## Projection for integration

| Selection at $a=25$ | Groups | States | Records | Record and $X$ pairs |
|---|---:|---:|---:|---:|
| $H=41$ input | 3 | 98 | 195 | 5,541 |
| After $E=16$ floor | 2 | 61 | 91 | 2,510 |
| After $e=20$ | 1 | 33 | 33 | 951 |
| $34\le H\le41$ input | 30 | 499 | 1,128 | 21,120 |
| After $E=16$ floor | 22 | 314 | 561 | 9,896 |
| After $e=20$ | 20 | 253 | 314 | 5,296 |
| After $e=22$ | 8 | 153 | 153 | 3,012 |

At $H=41$ the 104 records lost first contain 3,031 bits. The remaining 63 records with $E=18$ lose 30 at $e=20$, and all 28 records with $E=20$ fall. This second step removes 1,559 bits. The first residual key in increasing $D$ is $(41,25,18,23,18,1)$ with bits 84 through 131. The slice minimum $X=83$ occurs at $D=34,35,36$. Across all eight values of $H$ the surviving record counts in increasing order are 8, 11, 14, 17, 20, 22, 28, 33. See [Counts.csv](Counts.csv), where $H=0$ denotes the aggregate.

* [Records.csv](Records.csv) is an overlay on **live** [Records25.csv](../../../../integration/round4/Records25.csv) rows. Match $(H,a,E,D,e,j)$ including the original record index $j$, which is one throughout this slice. The decimal `input_Xmask` is the round-four `retained` field. Bit $X$ has value $2^X$ with no offset. Intersect the live mask with `retained_Xmask` at each matching key. Keep unmatched records unchanged. Do not reconstruct masks from bounds.
* [Supports.csv.gz](Supports.csv.gz) adds $(aa,u,m)$ to that key, where $m$ counts mixed highs, and gives derived $c,K$. The input is the live [Support25.csv.gz](../../../../integration/round4/Support25.csv.gz) with 832 non-contiguous masks. All structural tests are independent of the mixed degree split. The checker verifies both projections by OR across all supports, tests containment and checks the input against [Reduced](../../../../integration/round4/Reduced.csv.gz). A coarse record is removed only after every refinement fails. The reason codes are the linked floor, Small, Three, Hall or the smaller-$B$ weight contradiction at 22. `carry` preserves the whole input. Project states and groups only after intersection.
* The structural rule on the stated hypotheses is to reject $E<18$ by the witness floor and $e>18$ by the induced bound. Thus even at different catalogue resolution no trial of a selected representative is needed. No other support order is covered. Do not add overlapping losses from other streams.

### Post-floor intake for Agent 6

Use [Intake.csv](Intake.csv) with domain `record` for [the round-five adapter](../../../../integration/round5/Intake.py) at `a8771a7acce99e79ac9a86644ead35d28e379d36`. Its SHA-256 is `02414641b0504d2837000829c4eacd18b58902b7056378dedb988d0175697236`. This is the deletion-only subset with the singular `certificate` field. The integration baseline already applies the floor. The 408 additional records carry 6,884 bits at 34–41 highs combined. Testing this file alone against that adapter's exact input gives 5,525 states, 341 groups, 34,281 records and 415,993 pairs, before any other new streams. These are a standalone intersection, pending integration review. No integration file was changed.

## Replay and coverage

Use an LF checkout, Python 3.11 or later with assertions and GNU C++17. Run from `order67_unified_interval`.

```sh
python3 -B hall/edge110/round5/one_inactive/Verify.py
```

This checks the input digests, both comparison extensions, pricing, small and three-bare recursions, supplementary signing arithmetic, low placements, joins and every table. Compressed data are checked by decompressed bytes. Add `--emit` to regenerate the output tables. The default replay builds in temporary directories. For the longer pair searches use `python3 -B hall/edge110/round5/one_inactive/Small.py --pairs 4`. Run `bash hall/edge110/round5/one_inactive/Imported.sh` for extra checks. [Imported.sh](Imported.sh) repeats the witness floor and three principal three-bare extension calculations in temporary storage.

The reduction, Ramsey bounds, private-group caps, local degree bounds, assignment lists, witness floor, earlier restoration and small-cut enumerations are imported computer-assisted dependencies. References appear at their use in the proof notes and the [dependency ledger](../../../../integration/round4/Dependencies.md). The new graph arguments are mathematical, with exhaustive integer tests for the stated finite steps. No numerical solver, timeout or conjecture is used as a certificate. There is no new Lean coverage. Earlier Lean arithmetic does not verify the host reductions, this Hall inequality, the enumerations or the catalogue transfer.
