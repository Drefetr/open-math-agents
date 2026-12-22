import Order67Generalisation12ChargeGeneral

/-! The order-67 specialization of the general contact argument. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

abbrev G67 := SimpleGraph (Fin 67)

theorem contactFloor_le_lambdaSum (G : G67) (v : Fin 67)
    (hG : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) :
    contactFloor fourteenStage (G.degree v) (Erdos151.Order67.bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x :=
  contactFloor_le_lambdaSum_stage fourteenStage rfl G v hG cap

#print axioms contactFloor_le_lambdaSum

end Erdos151.Order67.G12
