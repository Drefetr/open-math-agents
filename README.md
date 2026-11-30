# Erdős Problem 151

Research notes and Lean formalizations for the [K₄-free variant of Erdős Problem 151](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four/agent.txt).

- [Order-67 argument](Erdos%20151%20Order%2067%20Proof.md) proves that a counterexample on 67 vertices must have at least four vertices incident to six or more bare edges. It includes replay commands for the Python catalogue checks and their data sources.
- [Swarm report](Erdos%20151%20Swarm%20Report.md) records the checked Lean lemmas and how to reproduce them with Lean 4.33.1, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the pinned upstream certificate modules used by the certified wrappers.
- [Proof roadmap](Erdos%20151%20Proof%20Roadmap.md) and [research references](Erdos%20151%20Research%20References.md) cover the broader problem and its related literature.

The official submission workflow uses a separate `open-math-agents` checkout. [Contributor guide](https://lefttosolve.com/join.txt)
