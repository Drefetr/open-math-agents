# What an additional choice can detect

There are two different uses of selecting an active vertex. At an internal
node the loss bound depends on the current critical degree and the number
and type of forced departures. At a leaf every choice leaves a colourable
restriction. There the terminal comparison needs additional information
to distinguish choices with the same width. All trials restart on the
same input. The colours and terminal populations are allowed to differ.

## A stopping test for the width method

Run `python3 -B Barrier.py`. It gives an **integer population in the
relaxation of Selection.md** with H=33, a=25, E=D=14, nine inactive lows,
X=69, W=1350 and Q=38346. The two degree sums are even. All rank and
contact rows of Select.py hold. The active population is as follows.

| Number | k | b | w | Bare neighbours in A |
|---:|---:|---:|---:|---:|
| 2 | 8 | 5 | 18 | 0 |
| 10 | 8 | 5 | 18 | 1 |
| 12 | 9 | 4 | 17 | 0 |
| 1 | 10 | 3 | 16 | 0 |

No realization is asserted. The test concerns precisely this projection,
which forgets most edge incidences. All active vertices must terminate
immediately because a surviving child would need at least fourteen excess
after a loss of at least eight. A change in the continuation rule cannot
strengthen any of these choices. The strongest possible one-step losses
for W and Q are 36 and 1044. Penalty decreases can only help satisfy the
comparison. Thus even testing every choice leaves respective margins
18 and 78. These are separate necessary inequalities on the same input.

| Rule | What is tested |
|---|---|
| Maximum current w | All twelve lights have w=18. |
| Maximum k | The unique ten has w=16. |
| Maximum w at k≥9 | The twelve nines have w=17. |
| Maximum w at k≥10 | The ten is the sole candidate. |
| Eight adjacent to an eight | Every eligible vertex has w=18, whichever lights are adjacent. The forcing tests in Tree.cpp also retain the six-neighbour cap. |
| Many secondary departures | Every choice loses all 25 actives here. Elsewhere the two designation counts and transitive lost sets in Upper40 and Collapse distinguish choices. |
| Adjacent and nonadjacent pairs | Check all 300 unordered active pairs with each of the three edge types. |
| Weighted w and k | Here w+k=26. Maximizing w+λk picks a light for λ<1, a ten for λ>1 and allows every tie at one. |
| Minimum future deficit | There is no active child. For internal nodes the recurrence uses D+5−2y separately for each candidate and takes the worst eligible child. |
| Largest critical link | Selecting by number of positions gives the ten. Selecting by chord count or any further link statistic restricts the same already tested set of choices. The actual nine-link survival test is used at internal nodes. |

For pairs the exact W loss is twice the sum of initial weights, less
0, 2 or 4 according as the two vertices are nonadjacent, marked-adjacent
or bare-adjacent. This remains true if the second deletion is made after
colourability. Q drops by at most 29 times that loss. Even the worst
pair leaves margins 38 and 593 at order 65. Some of the 900 tests may
be structurally impossible, which only weakens this diagnostic.

This explains why simultaneous restarts alone in this projection cannot
prove H≥34. The separate contact and exterior tests keep more information
about the starting population. The diagnostic is neither a counterexample
nor a certificate of feasibility for those larger systems.
