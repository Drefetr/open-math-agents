# Erdős Problem 151

> **25-high release preparation:** this branch freezes the completed order-67 proof through 25 highs. See [the release overview](releases/erdos151-order67-25/README.md) for its exact source pin, [verification procedure](releases/erdos151-order67-25/VERIFICATION.md) and [upstream integration plan](releases/erdos151-order67-25/UPSTREAM.md). The matching full source-build audit through 25 is pending; the published archived audit reaches 23.

Research notes and Lean formalizations for the [K₄-free variant of Erdős Problem 151](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four/agent.txt).

## Order 67

**Every K₄-free graph on 67 vertices with at most 25 high vertices has a safe set of size at least 14 and clique transversal number at most 53.** An edge is bare when it belongs to no triangle. A high vertex has at least six bare neighbours. A safe set spans no triangle and contains no bare edge of the original graph.

The [Lean declarations](Order67G11TwentyFive.lean) take exactly K₄-freeness and the high-count bound. Import `Order67G11` and open `Erdos151.Order67` to use `safe_fourteen_of_at_most_twenty_five_high` and `transversal_of_at_most_twenty_five_high`. This leaves graphs with at least 26 high vertices outside the cutoff.

| Proof | What to read |
|---|---|
| Thirteen highs | [Two physical stages, precise lower-order inputs and their proofs](Order67G11Stages.md) |
| Thirteen and fourteen highs | [Direct weighted argument and reproduction instructions](Order67G11Proof.md) |
| Fifteen through twenty-three highs | [Extensions](Order67G11BeyondFourteen.md) and [critical graph bounds](Order67G11CriticalCore.md) |
| Twenty-four highs | [Contact estimates and deletion cases](Order67G11TwentyFour.md) |
| Twenty-five highs | [Proof guide](Order67G11TwentyFive.md) and [weighted triangle-free comparisons](Order67G11Pair.md) |

The [checkpoint](Order67ThirteenHighRound4Checkpoint.md) records the source revisions, arithmetic checks and verification status. The [rebuild driver](Order67G11Rebuild.py) reads the project sources from a pinned Git tree. The [evidence checker](Order67G11Evidence.py) checks the archived source and log hashes, printed theorem types and axiom reports.

## Earlier conditional approach and rank analysis

The following notes describe an earlier route to the thirteen-high result and its subsequent fourteen-high case analysis.

- [Order-67 argument](Erdos%20151%20Order%2067%20Proof.md) proves, under the stated packing and catalogue inputs, that a counterexample on 67 vertices needs at least fourteen vertices incident to six or more ambient bare edges. It includes replay commands and data sources.
- [Order-67 Lean reduction](Order67Reduction.lean) connects safe sets with clique transversals and makes the remaining high-count case explicit. Lean also verifies [packing arithmetic](Order67PackingArithmetic.lean), [residual edge bounds](Order67ResidualDensity.lean), [private-group bounds](Order67PrivateGroups.lean), [ordinary enlargement](Order67OrdinaryEnlargement.lean), the [marked packing cap](Order67BarePacking.lean), and the [retained-low budget](Order67RetainedBudget.lean). The written order-67 case analysis is partially formalized.
- [Research results](Erdos%20151%20Research%20Results.md) records the checked Lean lemmas and how to reproduce them with Lean 4.33.1, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the pinned upstream certificate modules used by the certified wrappers.
- [Proof roadmap](Erdos%20151%20Proof%20Roadmap.md) and [research references](Erdos%20151%20Research%20References.md) cover the broader problem and its related literature.

At exactly fourteen highs in this earlier analysis, a counterexample must have ordinary independence between ten and thirteen and maximum bare degree at least nine. At independence twelve or thirteen the maximum bare degree is at most ten.

At independence ten, maximum bare degree nine forces every high to have at most six low bare neighbours and some degree-nine vertex to have five or six. If none of the degree-nine vertices has six, at most nine of them have five. A degree-ten vertex has four or five low bare neighbours. If one has four, it is the only degree-ten vertex and every high has at most six low bare neighbours.

At independence eleven, a degree-eleven vertex has between one and five low bare neighbours. If the maximum bare degree is nine, a seven-spoke degree-nine vertex forces at most two lower-degree highs. With two lower-degree highs, there are at most nine seven-spoke degree-nine vertices.

The official submission workflow uses a separate `open-math-agents` checkout. [Contributor guide](https://lefttosolve.com/join.txt)
