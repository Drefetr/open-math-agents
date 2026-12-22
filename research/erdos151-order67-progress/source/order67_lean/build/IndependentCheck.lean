import Order67G11TwentyFive

/-! Minimal independent consumer of the fresh order-67 objects.
It does not import or rely on any proof source tree; only the compiled
Order67G11TwentyFive module through LEAN_PATH. -/

namespace Order67IndependentCheck

open Erdos151.Order67

example {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 25) :
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_of_at_most_twenty_five_high h4 hc

example {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4)
    (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53 :=
  transversal_of_at_most_twenty_five_high h4 hc

end Order67IndependentCheck
