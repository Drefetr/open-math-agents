# Order 67 · Seven residual tens at 19 link edges

Assume the 44-high hypotheses of [the preceding reduction](Order67Triple36.md). Choose a degree-ten pivot v maximising neighbouring weight s, breaking ties by minimising residual edges e. Let S be its neighbourhood and R the remaining twelve vertices. Put t = |E(Q[S])| and let z count vertices of R of degree ten in Q.

**At e = 36 and t = 19, we now have 3 ≤ z ≤ 6.** The only remaining numerical possibilities with z = 7 at e = 36 have t = 20 and s = 8. This statement concerns the chosen pivot. The global 44-high exclusion is open.

## Why the two profiles can be checked together

Write populations in degree order eight, nine, ten. The only rows at e = 36, t = 19 and z ≥ 7 in domainTriple36.csv are

| Q | S | R | s | charge |
|---|---|---|---:|---:|
| (9, 6, 8) | (4, 6, 0) | (5, 0, 7) | 6 | 8 |
| (10, 4, 9) | (5, 4, 1) | (5, 0, 7) | 6 | 8 |

Indeed w(R) = 46 + s − 2t = 14, entirely accounted for by seven tens. Each such ten sees at most three other tens in R because its full neighbouring weight is at most six. If it sees three, its contacts in S are all eights. Every position of residual degree seven has at least two contacts and hence is a ten with exactly three contacts. The earlier forced-ten marks are redundant here.

The charge is 40 + s − 2t = 8. The two S populations allow different owner weights, so the replay checks each profile separately. Their checkpoint files agree byte for byte.

## Computation

Start with the degree-seven census after the three direct screens, verified against generation7.sha256. Replace the edge count with a zero forced mask. For each singleton domain run the [weight tests](Order67Triple36.md) and then only the [local transfer tests](Order67Transfer.md). The isolated working directory supplies the selected profile under the filename expected by the earlier code. The original domain files stay unchanged.

| Stage | First profile | Second profile |
|---|---:|---:|
| Screened residual representatives | 232,084 | 232,084 |
| After signature and initial lower-weight checks | 232,081 | 232,081 |
| After weight assignment | 70 | 70 |
| Rejected by local degree or neighbouring-weight bounds | 59 | 59 |
| Rejected by remaining profile feasibility tests | 11 | 11 |
| Surviving | **0** | **0** |

For two or three contacts, test support by exchange centres, raising the minimum possible weight if support fails. The direct orientation budget is 100,000 nodes. A timeout retains the row. Return code 1 in transfer.cpp covers a weight exceeding two or a neighbouring-weight violation. Code 2 rejects all remaining profiles. Here the charge bounds are automatic since there are at most twelve positions and 4 × 8 = 32. Only population and assignment restrictions can then reject the profile. No joint centre search is needed.

The checkpoint seven19.txt contains the edge count, charge, zero mask and twelve adjacency masks. The local pass removes the zero column because transfer.cpp uses a zero-initialised mask. The earlier countsTriple36.csv remains a historical table. The updated domainSeven19.csv has 37 profiles at t = 19 and 90 at t = 20 for this pivot at e = 36, with 7,982 heavy10 rows over all e.

## Verification

Run from order67_exclude44 with the sibling proof directories and the same dependencies as replayTriple.sh.

    bash replaySeven19.sh --short
    bash replaySeven19.sh --screened /path/to/scr
    bash replaySeven19.sh

The short run starts at the 70 records. The screened run checks the saved census hash, rebuilds both sets of 70 and compares each with the checkpoint. Both runs passed. The last command additionally regenerates the earlier census and was not run from scratch here. This is a computer-assisted result outside Lean.
