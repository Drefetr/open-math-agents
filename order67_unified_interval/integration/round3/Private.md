# Private-group audit for both Hall tables

Run `python3 -B Private.py` from this directory with Python 3.10+ and GCC supporting C++17. The driver regenerates the base graphs, verifies the historical [fortyTwo.cpp](../../../order67_exclude44/fortyTwo.cpp) output by SHA-256, runs an additional seven-vertex search in a temporary directory and compares **all 48 original floors and 522 new floors** against [Order67HallStreams.py](../../hall/Order67HallStreams.py). It uses no graph6 data or external Ramsey table. These finite checks and the graph argument below have no Lean verification here.

## Reduction

Follow [Coverage](../../inactive_recurrence/Coverage.md). At a safe set of d anchors, take a triangle-free comparison graph F on the exterior, with every independent set safe in the host. Let W consist of the unreached positions and a maximum ambient independent selection of marked singleton contacts at each anchor. Let the d private groups be the bare singleton contacts, partitioned by anchor. Each group is independent. An independent set of F in W and any i groups can be augmented safely by the other d−i anchors. The selected marked singles sharing an anchor are independent in the host, and these are the only contacts of the augmented anchors. Thus with h=13−d, the independence number is at most h+i. A group has size at most min(5,h+1) by the anchor's exterior degree and this inequality. Write P for the total group size. An anchor with five marked singles has empty group and contributes one to r₅. Charging one even for each of the other empty groups can only increase P+r₅.

For any vertex y, its F-neighbours in W and in the groups that meet its neighbourhood form an independent set. Hence

    d_W(y) + Σ_g max(0,d_g(y)−1) ≤ h.

Call the positive terms charges. At W the total available charge is at most Σ_y∈W (h−d_W(y)). No assumption about high, low or pure status enters this argument.

## Exhaustion

[privateBases.cpp](../../../order67_exclude44/privateBases.cpp) generates all triangle-free W up to isomorphism by taking a minimum-degree root. Its non-neighbours have independence number at most h−1, and the independent neighbours are specified by a multiset of independent masks on those non-neighbours. [Private44](../../../order67_exclude44/Order67Private44.md) describes the recursion and pruning. The generator finds no W at orders 18, 14, 9, 6 for h=5,4,3,2 respectively. At h=1,0 the elementary maxima are 2,0. These bounds also exclude larger orders by restriction.

[PrivateGroups.cpp](PrivateGroups.cpp) recomputes the independence number of every subset in each needed base by branching on its first vertex. It tries nondecreasing independent masks with repetition for positions of a private group, keeping the one-group independence bound h+1 for every selected subset of positions. A W vertex can meet at most h+1−d_W(y) members of one group. To test a pair, add every cross edge whose endpoint masks are disjoint, since all other edges would make a triangle. Require the two-group bound h+2 even in that supergraph. The family search tries patterns with repetition, checks every pair and charges W vertices separately. It skips a tail when the minimum charge of each remaining group already exceeds the total budget in sum.

| d | Order of W | Verified bound on P+r₅ | Reason |
|---:|---:|---:|---|
| 8 | 17 | 21 | Total charge ≤5. Each group of size r≥3 costs at least r−2. |
| 9 | 13, 12 | 18, 26 | Same charge test, with budgets 0 and 8 respectively. |
| 9 | 11 | 30 | No two fives, no five and two fours, no four fours. Excess above three totals at most three. |
| 10 | 8 | 24 | No two fours, no four and three, no five groups of size three. |
| 10 | 7 | 30 | No three fours. Two fours exclude two triples. One four excludes nine triples. |
| 10 | 6, 5 | 33, 35 | At most three and five fours respectively. |
| 11 | 5, 4 | 22, 26 | Each triple costs at least one. Total budgets 0 and 4. All 18 labelled bases of order four are tested. |

All remaining entries use d·min(5,14−d). In particular this gives **40** at (d,|W|)=(8,16). Even using this weaker number all 95 prices have unchanged floors. Indeed q=67−a−16≤26 for a≥25, so both 27 and 40 give max(q,2q−C)=q. The claimed 27 in that cell is unnecessary for this particular proof. Dependence of older cuts on historical inputs remains a separate question.

## Joint choices at ten anchors

For orders six and five, and for two fours and two triples at seven, use the search in [FortyTwo](../../../order67_exclude44/Order67FortyTwo.md). For every pair it lists inclusion-minimal cross-edge sets meeting every independent-set demand. Any true completion contains such a choice for each pair. Propagation rejects excess charge at a group vertex and triangles through edges forced in all choices. At order five the program also tests independence in an enlarged graph containing every possible completion of the chosen minimal edges.

For one four and nine triples at order seven the driver changes the target in a temporary copy, enables branching after propagation and treats **any complete consistent choice as a failure of the audit**. There are 319,575 lists after pair and W checks. Of these, 33,508 survive initial propagation. None permits a complete choice. The augmented-graph step is unnecessary for this target.

The historical line P≤31−3r₅ at order seven uses the fact that r₅=8 cannot occur. Indeed 2r₅≤j≤|W| since each set of five marked singles contributes at least two selected vertices. One can also bound P+r₅ directly without this restriction. Two fours and at most one triple give at most 8+3+7·2=25, including one unit per empty group. With one four at least one other anchor contributes at most two, giving 4+8·3+2=30. With no four the bound is immediate. These conclusions avoid that intermediate estimate.
