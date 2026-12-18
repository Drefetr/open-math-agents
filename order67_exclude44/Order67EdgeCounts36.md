# Order 67 · Extreme counts of residual tens at 36 edges

Continue [the seven-ten reduction](Order67Seven19.md) for a hypothetical 44-high example. A vertex of the critical core Q has weight equal to its Q-degree minus eight. Choose a ten v maximising neighbouring weight s and breaking ties by minimising the edge count e in its twelve-vertex residual R. Write S for its neighbourhood, t for the number of edges in S, and z for the number of tens in R.

**At e = 36 we have 3 ≤ z ≤ 5 if t = 19 and 2 ≤ z ≤ 6 if t = 20.** These are the only possible t. In particular at least two residual vertices are tens and at least six are not tens.

## The classes

At this boundary the populations of eights, nines and tens in R are determined by three numbers. The residual weight is W = 46 + s − 2t, so the populations are (12 − W + z, W − 2z, z). In particular at t = 19 and z = 6 there are s − 4 nines and 10 − s eights. At t = 20 and z = 7 all five other positions are eights since s = 8. At t = 20 and z = 1, the unique ten must have residual degree seven by the [paired argument](Order67Paired36.md). The forced masks can have at most one bit in this last class.

Start with domainSeven19.csv. Select all seven profiles at t = 19, z = 6. Separately select the eleven profiles at t = 20, z = 1 together with both profiles at t = 20, z = 7. All the tests in a column use the union of that column's profiles. No graph is counted twice within a column.

| Stage | t = 19 | t = 20 |
|---|---:|---:|
| Marked representatives | 232,084 | 232,084 |
| After initial lower weights | 231,788 | 231,788 |
| Compatible with a selected profile | 34,173 | 46,518 |
| Local transfer, 8,000 nodes | 7,765 | 4,933 |
| Joint centres and owner restrictions | 11 | 24 |
| Local transfer, 100,000 nodes | 8 | 6 |
| Joint centres and owner restrictions | 3 | 0 |
| Contact embeddings and support | 0 | 0 |

Each record uses the [simultaneous marks](Order67Triple36.md) and the largest compatible charge 40 + s − 2t. The transfer and joint passes recompute compatibility under the same marks. Both passes use the owner table. An orientation timeout keeps a possible row, and a joint search reaching its budget keeps the current case. At t = 20 the final contact pass has no input.

For the last three graphs at t = 19, project each possible full link onto the known internal neighbours and its two or three contacts. For each contact record the degree among the contacts and its adjacency mask on the internal neighbours. Each selected exchange row must fit in a common tuple at every affected position. The support test eliminates a role only if it has no supporting tuple, and a row only if it has no remaining role at some member. The [transfer argument](Order67Transfer.md) and [support replay](Order67Triple36.md) give the detailed necessary conditions.

## Reproduction

Run in order67_exclude44 with the sibling proof directories, Python 3.10+, GCC with C++17 assertions enabled, GNU utilities and Bash.

    bash replayEdgeCounts36.sh --short
    bash replayEdgeCounts36.sh --marked /path/to/marks
    bash replayEdgeCounts36.sh

The first command starts at edgePre19.txt and edgePre20.txt. The second starts from the 232,084 marked representatives bound by triple18.sha256. The third regenerates the census and marks. Each selected CSV is read in its own temporary directory. The checked computation was run in stages from the hashed marks and replayed from the two short checkpoints. The entire generation was not rerun. This is a computer-assisted result outside Lean.

The updated domainEdgeCounts36.csv contains 30 and 77 remaining profiles at the two link sizes respectively, a total of 107. Other pivot choices and residual sizes are unchanged. The overall 44-high case is open.
