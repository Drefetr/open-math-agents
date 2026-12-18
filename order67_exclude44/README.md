# Order 67 · The 44-high exclusion

The [closing proof](Order67Finish44.md) gives **h ≤ 43** under the [45-high theorem's assumptions](../order67_exchange45/Order67Exclude45.md). This is a computer-assisted mathematical argument. Lean checks the incidence summation and contradiction given the pointwise bounds. The graph reduction and finite checks remain computer-assisted. Earlier notes and CSVs record intermediate stages.

## Run the consolidated checkpoint

From this directory use `bash replayCheckpoint44.sh` with Lean 4.33.1, Bash, GNU tools, Python 3.10+ and GCC with C++17 and OpenMP on x86-64. The script checks the nine included Lean files, reruns the end of the maximum-ten argument and the two residual checks from stored lists, tests the final inequalities in Python and C++, and regenerates the 3,050 historical private-group bases. Keep assertions enabled. See [the terminal proof](Order67Finish44.md#replay) for longer census regeneration commands. This is a checkpoint replay and assumes the earlier results, including the order-22 census.

At the largest permitted population, 18 nines, the rank lower bound is 606 and the local upper bound is 600 for the same quantity, twice the sum of link edge counts. Thus the remaining profiles are all impossible. No additional profile census is needed.

## Dependency guide

| Part | Proof |
|---|---|
| Core order and degree bounds | [First reduction](Order67Exclude44.md) |
| Earlier private-group bounds | [Regenerated bases and table checks](Order67Private44.md) |
| Maximum degree ten | [Final census, capacities and direct exchanges](Order67FinishTen.md) |
| Maximum degree nine | [Eleven-set exclusion](Order67ElevenSide.md), [independent contacts](Order67IndependentNine.md) and [centre count](Order67CentreBudget.md) |
| Population bound | [At most eighteen nines](Order67Charge18.md) |
| Common inequality for all remaining populations | [Reversal and integer certificate](Order67Finish44.md) |
| Conditional summation proof | [Order67Closing44.lean](Order67Closing44.lean) |

Run `bash replayFinish44.sh` for the closing checks from stored survivors. The expected output is in [replayFinish44.log](replayFinish44.log). The proof gives the commands for larger replays and specifies the earlier dependencies.


## Scope for the next case

For 43 highs there are 24 lows. Distinguish 22, 23 and 24 active core vertices until each case is justified. The 44-high proof uses ambient incidence. It does not by itself prove that every critical core has at least 24 vertices. This result also leaves the separate lower-high frontier and upstream hypotheses to be handled.
