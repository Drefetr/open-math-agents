import order67_lean.endpoint25.Bridge

namespace Erdos151.Order67.Endpoint25

open Exterior41 (Host)
open Adapters (highCountOn SafeOn)

theorem apply25
    (endpoint : ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → highCountOn G ≤ 25 →
      ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ SafeOn G T) :
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  exclude25_of_safe @endpoint

theorem boundary (endpoint : Safe25) (G : Host) (k : Reduction.K4Free G)
    (c : Reduction.Cap G) (h : Reduction.highCount G = 25) : False :=
  exclude25_of_safe endpoint G k c (by omega)

theorem only26 (endpoint : Safe25) (G : Host) (k : Reduction.K4Free G)
    (c : Reduction.Cap G) (h : Reduction.highCount G ≤ 26) :
    Reduction.highCount G = 26 := by
  fail_if_success have _bad := exclude25_of_safe endpoint G k c h
  exact Nat.le_antisymm h (Nat.lt_of_not_ge (exclude25_of_safe endpoint G k c))

example : ¬ (∀ n : Nat, n ≤ 26 → n ≤ 25) := fun h => (by decide : ¬ 26 ≤ 25) (h 26 (by decide))

#check apply25
#print axioms Safe25
#print axioms graphInterface
#print axioms exact_statement
#print axioms exclude25_of_safe
#print axioms apply25
#print axioms boundary
#print axioms only26

end Erdos151.Order67.Endpoint25
