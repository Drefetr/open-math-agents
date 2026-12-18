# Order 67 · Closing 36 edges at the maximum-weight ten

Under the [44-high hypotheses](Order67Exclude44.md), suppose the 23-vertex critical core Q has maximum degree ten. Choose H maximising the weight s of its neighbourhood S, breaking ties by minimising the edge count e of the residual R on the twelve nonneighbours. Weights are Q-degrees minus eight. Write t for the edge count in S.

**The selected H satisfies 28 ≤ e ≤ 35.** This also bounds the minimum-e choice M from above by 35. Arbitrary tens still have an upper bound of 38. This is a computer-assisted proof outside Lean.

## Packing ten orientation clauses

At e = 36 the [matched tables](Order67Matched36.md) leave 21 profiles at t = 19 with s ≤ 7 and 65 at t = 20 with s ≤ 9. For u in S let its row be the set of neighbours in R. Every row is triangle-free of size three through seven by the [row bounds](Order67Peeling.md). The total of their charges is

    P = Σ (row size − 3) = 40 + s − 2t ≤ 9.

For any [verified orientation](Order67Exclude44.md) on R, some row must contain a conflict. Otherwise the colouring extends to Q. Each conflict is a triangle-free four-set consisting of an internal blue edge and the two heads of its endpoints. A clause is the list of all such alternatives for a single orientation.

Find ten orientations such that every triangle-free mask M of size three through seven meets at most |M| − 3 of their clauses. Here a mask meets a clause when it contains at least one alternative. **An actual completion would have to meet ten clauses using at most nine units of charge.** Even if a clause is met by several rows, summing the mask bounds over the ten rows still gives a contradiction. An orientation with no conflicts suffices by itself.

This is the unit-weight version of the [weighted conflict certificate](Order67Balance36.md). Instead of listing all clauses first, pack36.cpp grows the collection during the search. As soon as a mask reaches capacity it forbids all four-subsets of that mask as conflicts for the next orientation. The search tries conflict bounds one through five with 50,000 recursive nodes per bound, starting a fresh packing on each of three triangle orders. Incompleteness of the search only retains more cases.

## Separate verification

For each input the search writes a count and the encoded head assignments. A zero count retains that graph. Each four-bit digit is zero for no head and otherwise one plus the head index, starting with the least significant digit for vertex zero. The verifier checkPack36.cpp reads the original graph and the witnesses. It does not use the search's conflict tracking or saturation tests.

It reconstructs the red edges, checks every triangle for both colours and reconstructs the conflicts of every orientation. For each four-set it records a bit for each clause containing that alternative. A separate bit denotes a triangle. In increasing mask order it takes the union of the bit sets on the immediate subsets and the mask itself. This computes exactly the clauses met and whether the mask contains any triangle. It checks the charge bound on every triangle-free mask of size four through seven. A size-three mask cannot meet a four-set. The verifier keeps a separate output list, compared byte for byte against the search output.

## Census and completion

The input is the same 232,084 marked representatives as in [the forced-ten proof](Order67Triple36.md). The packing ignores the marks, which remain attached for subsequent tests. The count fell to 5,774 after the first order, 1,141 after the second and **643** after the third. No graph is removed solely because of a search timeout.

| Stage | t = 19 | t = 20 |
|---|---:|---:|
| Remaining after packing | 643 | 643 |
| Compatible with a remaining profile | 99 | 338 |
| After local transfer | 10 | 9 |
| After joint centre and owner restrictions | 2 | 3 |
| After simultaneous contact embeddings and support | **0** | **0** |

These columns are separate tests of the same inputs. Graphs may appear in both. Use the [joint tests](Order67EdgeCounts36.md) at 100,000 direct orientation nodes including the owner restrictions, then the [contact embedding](Order67Transfer.md) and [support tests](Order67Triple36.md) on the last records. At t = 20 use the tied-link restriction in the contact pass. This argument handles all 86 profiles together, including the 32 with s = 6.

Removing these H profiles and rerunning [the extremal matching rule](Order67Matched36.md) removes 86 M profiles at 36 and 74 at 35. The tables for H and M now agree at 35, with 523 rows each before any further reductions. The overall 44-high case remains open.

## Replay

From order67_exclude44 with the published sibling directories, Bash, GNU tools, GCC C++17 with assertions enabled and Python 3.10+ run

    bash replayFinish36.sh --short
    bash replayFinish36.sh --marked /path/to/marks
    bash replayFinish36.sh

The short run starts at packed36.txt. The second command starts at the SHA-256 checked marks. The last command additionally generates the census and the marks. The result was computed in stages from the saved marked census. A second packing run wrote witnesses and passed the separate verifier on all 96 shards. Its remaining graphs matched the first run exactly. The short replay rebuilt the final tables and matched all intermediate hashes. The entire earlier census was not generated afresh. Set JOBS to control parallelism in the packing step.
