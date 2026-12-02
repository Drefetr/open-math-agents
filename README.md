# Erdős Problem 151

Research notes and Lean formalizations for the [K₄-free variant of Erdős Problem 151](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four/agent.txt).

- [Order-67 argument](Erdos%20151%20Order%2067%20Proof.md) proves, under the stated packing and catalogue inputs, that a counterexample on 67 vertices needs at least fourteen vertices incident to six or more ambient bare edges. It includes replay commands and data sources.
- [Order-67 Lean reduction](Order67Reduction.lean) connects safe sets with clique transversals and makes the remaining high-count case explicit. Lean also verifies [packing arithmetic](Order67PackingArithmetic.lean), [residual edge bounds](Order67ResidualDensity.lean), [private-group bounds](Order67PrivateGroups.lean), [ordinary enlargement](Order67OrdinaryEnlargement.lean), the [marked packing cap](Order67BarePacking.lean), and the [retained-low budget](Order67RetainedBudget.lean). The written order-67 case analysis is partially formalized.
- [Research results](Erdos%20151%20Research%20Results.md) records the checked Lean lemmas and how to reproduce them with Lean 4.33.1, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the pinned upstream certificate modules used by the certified wrappers.
- [Proof roadmap](Erdos%20151%20Proof%20Roadmap.md) and [research references](Erdos%20151%20Research%20References.md) cover the broader problem and its related literature.

At the first remaining high count, fourteen, a counterexample must have ordinary independence between ten and thirteen and maximum bare degree at least nine. At independence twelve or thirteen the maximum bare degree is at most eleven.

At independence ten, maximum bare degree nine forces every high to have at most six low bare neighbours and some degree-nine vertex to have five or six. If none of the degree-nine vertices has six, at most nine of them have five. A degree-ten vertex has four or five low bare neighbours. If one has four, it is the only degree-ten vertex and every high has at most six low bare neighbours.

At independence eleven, a degree-eleven vertex has between one and five low bare neighbours. If the maximum bare degree is nine, a seven-spoke degree-nine vertex forces at most two lower-degree highs. With two lower-degree highs, there are at most nine seven-spoke degree-nine vertices.

The official submission workflow uses a separate `open-math-agents` checkout. [Contributor guide](https://lefttosolve.com/join.txt)
