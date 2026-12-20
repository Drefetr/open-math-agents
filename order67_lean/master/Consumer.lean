import order67_lean.master.Master

/-! Check the order-67 statement independently of the proof body. -/
open Erdos151.Order67
open SimpleGraph

example (upper : Erdos151.H 67 ≤ 14) (endpoint : Endpoint25.Safe25)
    (catalogues : Master.Local) (original : Master.Lower) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67 upper endpoint catalogues original local28 h33 h34 h35to39

#print axioms Erdos151.Order67.Master.rows
#print axioms Erdos151.Order67.Master.fee_eq
#print axioms Erdos151.Order67.Master.saved_eq
#print axioms Erdos151.Order67.Master.savings
#print axioms Erdos151.Order67.Master.recovery_eq
#print axioms Erdos151.Order67.Master.margin_eq
#print axioms Erdos151.Order67.Master.score
#print axioms Erdos151.Order67.Master.select
#print axioms Erdos151.Order67.Master.facts
#print axioms Erdos151.Order67.Master.live26
#print axioms Erdos151.Order67.Master.fixed
#print axioms Erdos151.Order67.Master.lower33
#print axioms Erdos151.Order67.Master.support_union
#print axioms Erdos151.Order67.Master.union_all
#print axioms Erdos151.Order67.Master.eight
#print axioms Erdos151.Order67.Master.gain
#print axioms Erdos151.Order67.Master.greedy
#print axioms Erdos151.Order67.Master.history
#print axioms Erdos151.Order67.Master.run
#print axioms Erdos151.Order67.Master.exhaust
#print axioms Erdos151.Order67.Master.exclude34
#print axioms Erdos151.Order67.Master.realize
#print axioms Erdos151.Order67.Master.verified
#print axioms Erdos151.Order67.Master.excludeLater
#print axioms Erdos151.Order67.Master.noObstruction
#print axioms Erdos151.Order67.Master.of_upper
#print axioms Erdos151.Order67.Master.master67
#print axioms Erdos151.Order67.Master.bound53
