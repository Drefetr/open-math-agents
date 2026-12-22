# Order 67 · Current 44-high reduction

**The bound h ≤ 43 remains open.** Under the [44-high assumptions](Order67Exclude44.md), the 22-active case has been excluded. All 23 lows must be active in the critical core Q. The following are necessary conditions, not examples of graphs.

* The [ambient coverage argument](Order67ChargeEight.md) gives 8 ≤ B ≤ 24 for the core excess, so 96 ≤ |E(Q)| ≤ 104.
* If Q has maximum degree ten, select H maximising neighbouring weight s and breaking ties by minimum residual edges e. The [packing proof](Order67Finish36.md) eliminates the entire e = 36 boundary. This leaves 28 ≤ e ≤ 35. The same interval holds at the minimum-e choice M. Other tens may still have e through 38.
* If any ten has e = 35 then [its residual maximum degree is seven or eight](Order67Near35.md). For H, the 453 profiles here split into the five link sizes 16 through 20. The numerical branch tests are in branch35.csv.
* If Q has maximum degree nine, select a nine maximising e. Then 35 ≤ e ≤ 42, improved to [e ≥ 37 when there are eight nines](Order67NineLimit.md). No triangle-free subset of Q has twelve vertices in this branch.

## Current numerical tables

The file domainContact35.csv is the updated table. The pivot conventions overlap. No row count below counts graphs.

| Pivot convention | Before this reduction, domainMatched36.csv | Now |
|---|---:|---:|
| Maximum s among tens, then minimum e | 7,941 | 7,129 |
| Minimum e among tens, then maximum s | 9,317 | 8,177 |
| Arbitrary ten | 10,724 | 9,454 |
| Maximum e among nines when there is no ten | 186 | 181 |

The [two-pivot contact proof](Order67Contact35.md) uses the [three-light-contact theorem](Order67LightPath.md). To eliminate the next boundary by the same method, the remaining graphs must be covered in both nonregular degrees. At H with e = 35, total charge is at most 12, so 13 checked unit clauses suffice whenever such a packing can be found. This is a sufficient certificate criterion. Its failure does not imply a completion.

## Replaying this stage

Run the following inside order67_exclude44 with the published sibling proof directories and Python 3.10+, GCC with C++17, Bash and GNU utilities. Leave assertions enabled.

    bash replayProgress35.sh

The default starts at the packed checkpoint for 36 and regenerates the maximum-degree-six census at 35. To include the packing computation from a saved marked census use the following command.

    bash replayProgress35.sh --marked /path/to/marks

Use --full to regenerate the earlier degree-seven census and marks. This stage relies on prior reductions, including the already excluded maximum-degree-six and eight branches at 36. It does not repeat their proofs. The new arguments are mathematical and computer-assisted. The Lean arithmetic files in the repository do not formalise these new results.

The default replay passed. Its output is saved in replayProgress35.log with temporary paths normalised. The packing witnesses at 36 were checked separately for all 232,084 records from the marked census. The 35-edge degree-six census was repeated from its bases. The remaining degree-seven and eight cases and the general maximum-nine case still require proof.
