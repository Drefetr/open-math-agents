import order67_lean.endpoint25.Equivalence

namespace Erdos151.Order67.Endpoint25
open Exterior41 (Host)

example :
    (∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → Adapters.highCountOn G ≤ 25 →
      ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Adapters.SafeOn G T) →
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  fromSafe25

theorem at25 (safe : SafeThrough 25) (G : Host) (k : Reduction.K4Free G)
    (cap : Reduction.Cap G) (hc : Reduction.highCount G = 25) : False :=
  fromSafe25 safe G k cap hc.le

theorem atMost26 (safe : SafeThrough 25) (G : Host) (k : Reduction.K4Free G)
    (cap : Reduction.Cap G) (hc : Reduction.highCount G ≤ 26) :
    Reduction.highCount G = 26 := by
  fail_if_success have wrong : False := fromSafe25 safe G k cap hc
  exact Nat.le_antisymm hc (Nat.lt_of_not_ge (fromSafe25 safe G k cap))

#check fromSafe25
#print axioms SafeThrough
#print axioms transport_iff
#print axioms fromSafe25
#print axioms lower33_iff
#print axioms at25
#print axioms atMost26
end Erdos151.Order67.Endpoint25
