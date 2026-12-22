# G12 contact bounds: checked handoff

Base: Drefetr/open-math-agents, research/order67-ten-high, 289c413a69db2134ca4e4ecec391029f124ac31e. This bundle supersedes the clipping-only handoff and includes those two unchanged modules. The six modules were checked in isolation before this commit.

## What now passes

- ClipLedger and ClipContactBridge: shared doubled clipping, exact high bare-path mass and pair deduction.
- RawAll: transports the marked incidence into any triangle-free extension of the actual marked link, on the same neighbour subtype. A distance-two witness prevents the endpoint pair becoming an edge in the extension. The exact bare count and the complement-edge bound give the all-root raw budget.
- RawHigh: exact restricted bare–bare total, plus the bound on marked-root incidences. The mixed term uses at most two units per adjacency (bare and marked-witness terms are disjoint) and at most s−2 eligible outsiders per marked neighbour.
- ContactBounds: upper bounds on both actual clipped sums; identifies the doubled W term with the scan's coordinates and obtains both signed score lower bounds from any verified per-root floor.
- Order67Contacts: specialises both signed bounds to the fourteen and fifteen stages and checks the two stages use exactly the same local contact floor.

Build the modules in the order listed above. The isolated build used Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with the transitive contact-count dependencies from the pinned repository head. The audit is attached. These are not full repository or end-to-end cutoff checks.

## Immediate integration

Start at order67_contact_score_bounds, not the older abstract undoubled GlobalArithmetic wrapper. Supply the degree cap, the same family of triangle-free link completions used in your child proof (transport the Fin h labels to the marked-neighbour subtype), and for the floor pass contactFloor_le_lambdaSum from ChargeLower. The latter connection has not been compiled as part of this bundle: the new interface takes it explicitly. Use the two resulting signed bounds with doubled_population_arithmetic and the actual stage coefficients.

The remaining substantial proof work is the recursive child potential floors and connecting the rooted deletion choices and their scores to the legal finite scan. Do not treat this bundle as closing order 67, either remaining rank, or the upstream theorem.
