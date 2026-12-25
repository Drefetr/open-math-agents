# Erdős Problem 151

Research notes and Lean formalizations for the [K₄-free variant of Erdős Problem 151](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four/agent.txt).

## Safe sets at orders 85 and above

**Every K₄-free graph on n ≥ 85 vertices has a safe set of size at least min(15, H n).** Here H n is the largest independent-set size guaranteed in every triangle-free graph of order n. A safe set spans no triangle. Every edge it spans must lie in a triangle of the original graph. The resulting clique transversal bound is n − min(15, H n). This gives the full target when H n ≤ 15. The unrestricted problem remains open.

[GeneralCap14Direct.lean](GeneralCap14Direct.lean) proves that if all safe sets have size at most 14, the edges in triangles admit a two-colouring with no monochromatic triangle. The [proof guide](Cap14Research/README.md) also covers the separate [scalar contact estimate](GeneralCap14SmallScalar.lean), [witness floors of 27 and 16](GeneralWitnessOrder.lean) and reproduction commands. The [general-order checkpoint](GeneralN_Checkpoint.md) records the builds and dependency checks.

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
