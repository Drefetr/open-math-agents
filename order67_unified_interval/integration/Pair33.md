# Complementary successors at 33 original highs

**Intermediate snapshot.** See [Transport](Transport.md) for the subsequent reduction to 179 origins and exclusion of the three-vertex support.

For every signed, diameter-completed successor of an **original** noncolourable obstruction with 33 highs, the combined necessary conditions give

    26 ≤ a ≤ 34,    65−a ≤ H ≤ 67−a ≤ 41,    0 ≤ r ≤ 2,
    X ≥ 79 + 3r + m + 2[r+m=3].

Here H is the completed count, r its inactive low count, m the mixed high count and X the completed pure excess. The exterior support has size n=r+m because a pure vertex in this completed graph has degree at least six. Thus n is the number of exterior vertices incident to the retained marked graph. It is unchanged under reversal. Every minimal witness spans A by [Restart](../simultaneous_selection/transition/Restart.md). At this **origin** each of them therefore has order at least 26. This does not give a universal order-26 theorem.

## Dependencies and replay

The [joint proof ledger](JointProof.md) and published integer search at 0510b76c2453d2f5c58ff32c674f0f25892ee9f2 are the base. The additional source is [transition](../simultaneous_selection/transition/) at 6c171acffd40dab3e7386ef6c07be2037ed75b9c. [PairInputs.sha256](PairInputs.sha256) pins the 25 new files, the earlier manifests and the inputs of this pass. Use the software listed in JointProof with Lean 4.33.1 on PATH. From this directory run

```bash
bash Complete33.sh --all /tmp/order67-pair
```

The wrapper runs RoundTwo, then Replay.py and Population16.py, the four Lean checks and the paired search. With existing layers use `bash Complete33.sh --cached /tmp/order67-pair`. The cached pass skips specialist source generation and checks the integration replay including both integer searches. The standalone projection command is `python3 -B Pair33.py /tmp/order67-pair` after RoundTwo. Add `--write` to regenerate the three outputs.

## Original cuts

* [Early25](../simultaneous_selection/transition/Early25.md) removes eight remaining triples at a=25, e₀=18 using the exterior rank expectation and contact prices. At e₀=16 [Sixteen](../simultaneous_selection/transition/Sixteen.md) removes eight at D₀≤23, and [Last25](../simultaneous_selection/transition/Last25.md) removes D₀=24,25. The separate deletion comparisons are alternatives on one profile. Their starter savings are never added to the random-order savings. The finite checks include 103,164 graphs at order nine and 145,635 chord tests at eight crossings.
* Selection.csv by itself leaves 399 of 514 triples. Joining it by (a,e₀,D₀) with the 309 in OriginalRoutes.csv leaves **291**. In particular the former e₀=14 alternatives cannot contain a critical witness of excess at least 16. [Origins33.csv](Origins33.csv) records one reason per excluded triple in program order.
* At E=16 the union is a single witness since each witness spans its own support and already costs 16 excess. A proper smaller support would require the extra deletion charge from JointProof, and additional edges on the same support would increase E. [Population16](../simultaneous_selection/transition/Population16.md) removes 59 of 204 populations. All seven degree vectors used in the 6,491 E=16 records remain on the open list. The other 36,841 records are outside this check. No reduced H=33 record has a=25. Consequently this update leaves the main 6,942-state count unchanged.

There is a short proof of the promotion bound. Write u₀ for original active degree slack. From the 291 original triples and their slack masks, the marked cut c₀=D₀−e₀−u₀ is at most 12. Only (a,e₀,D₀)=(31,16,28),(34,18,30) can reach 12. The final cut c is at most c₀. At c≤11, [SmallCut](../simultaneous_selection/transition/SmallCut.md) and [Eleven](../simultaneous_selection/transition/Eleven.md) give n≤2. At a=34 there is no inactive low. At a=31 at least one promotion is compulsory because staying at 33 highs would require a≥33 by JointProof. Hence r≤2 in every case. At r=2 the cut is at least nine, so e₀≤18 by Restart.

## Common signed data

For [opposite signs](../simultaneous_selection/transition/BeforeCompletion.md) the edited edge set is fixed. Every touched triangle still sees both signs and every untouched marked edge remains in an untouched triangle. Thus the retained marked graph, E, e, c and n coincide. Completing by bare insertions can only decrease each active bare debt. Counting changed active endpoints gives

    D₁ + D₂ ≤ 2D₀ − (e₀−e) − (c₀−c) = budget.

[Pair33.py](Pair33.py) specialises a temporary copy of the checked Fibre.cpp. It retains the existing search on each side with fixed u and m, intersecting the original X and inactive defect bounds. The advanced dominance comparison is within one m. It keeps every possible c₀ from the original mask and does not preselect the cheaper sign. The main 43,332 records must still compare byte for byte. Each of 13,544 one-side rows represents one origin, record, u and m. Expand into 48,234 rows with distinct choices of c₀. Group by the original id, E,e,c,c₀,n. An opposite projection exists for the debt test precisely when D plus the minimum D in this group is at most the budget. The group may contain the side itself. No row fails this last comparison. It is important that reversal need not preserve H, D, m or X separately. Actual shared incidence, original edit counts by vertex and a common retained marked graph remain untested.

The [paired catalogue](Pairs33.csv.gz) gives the first-side minimum X and one accompanying t for each such row. The favourable flag tests 2D≤budget. At least one orientation must have this flag. Projecting the flagged rows recovers every earlier route key and X minimum after removing a=25. [Successors33.csv](Successors33.csv) counts each origin/record pair once, including when several crossings or populations work.

| Sign scope | Origins | States | Groups | Records | Origin/record pairs |
|---|---:|---:|---:|---:|---:|
| Either orientation | 291 | 522 | 67 | 1,091 | 8,865 |
| Favourable orientation | 291 | 522 | 67 | 969 | 7,754 |

The following are exact projected lower endpoints. For example, proving X≤78+3r+m+2[n=3] for these successors would suffice to exclude this origin. The constant 78 cannot be increased using only these lower bounds with the indicated coefficients. At r=2 only 14 states, 15 records and 29 origin/record pairs survive.

| n | r=0 | r=1 | r=2 |
|---:|---:|---:|---:|
|0|79|—|—|
|1|80|82|—|
|2|81|83|85|
|3|84|86|88|

## The only three-vertex support

The projection permits n=3 only at original id 381 with a=31, E=e=e₀=16, D=D₀=28, c=c₀=12 and u=0. No active incidence was changed. The three possibilities have H=34,35,36. **These three exterior vertices must form a marked triangle with marked degrees 5,6,7.**

Indeed their marked degree sum is 12 plus twice their internal edge count, at most 18. If any degree is eight or more the other two must both be five and adjacent, contrary to [Peeling](../inactive_recurrence/closure43/Peeling.md) on that pair. With all degrees at most seven, the same theorem on the triple gives sum at least 18. Thus all three edges occur. The sorted degrees are 5,6,7 or 6,6,6 after excluding adjacent fives. In the latter case the peeling bound is tight. By [Tight](../inactive_recurrence/closure43/Tight.md) the last block has at least three sixes and hence consists of the whole triple. In the family link at any centre its two interior positions both see the endpoints of the same exterior four-vertex path. Either endpoint is adjacent in the host to all three centres. With their triangle this gives a forbidden four-clique. The argument restricts this stratum without claiming that the remaining degree pattern exists.

## Formal scope

[Pair33.lean](Pair33.lean) in Erdos151.Order67.Integration.Pair33 checks reverse, partner, promotions and three. The four axiom reports use only propext, Classical.choice and Quot.sound. These are arithmetic implications. The graph sign reversal, the catalogue-to-hypothesis steps, the minimal unsatisfiable family classification and the four-clique argument are mathematical or computer-assisted inputs outside these Lean theorems.
