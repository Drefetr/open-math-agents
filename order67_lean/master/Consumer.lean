import order67_lean.master.Master

/-! Check the order-67 statement independently of the proof body. -/
open Erdos151.Order67
open SimpleGraph

example : Erdos151.H 67 ≤ 14 := Master.upper67

-- An adjacent pair is covered by one slot. With no forbidden differences
-- the same two vertices require two slots, even at positive search depth.
example : Master.maskSearch 2 0 1 3 = true := by decide +kernel
example : Master.maskSearch 0 2 1 3 = false := by decide +kernel
example : Master.maskSearch Master.differences 0 13 Master.candidates = false := by decide +kernel

example (endpoint : Master.ReducedEndpoint)
    (catalogues : Master.Local) (original : Master.Lower) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67 endpoint catalogues original local28 h33 h34 h35to39

example (endpoint : Endpoint25.Safe25)
    (catalogues : Master.Local) (original : Master.Lower) (local28 : Master.Local28)
    (h33 : Master.At33) (h34 : Master.At34) (h35to39 : Master.Terminal) :
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Master.master67_of_safe25 endpoint catalogues original local28 h33 h34 h35to39

#print axioms Erdos151.Order67.Master.low_spec
#print axioms Erdos151.Order67.Master.low_power
#print axioms Erdos151.Order67.Master.low_eq
#print axioms Erdos151.Order67.Master.drop_safe
#print axioms Erdos151.Order67.Master.empty_mask
#print axioms Erdos151.Order67.Master.pair_sound
#print axioms Erdos151.Order67.Master.search_sound
#print axioms Erdos151.Order67.Master.difference_list
#print axioms Erdos151.Order67.Master.no_sum
#print axioms Erdos151.Order67.Master.increasing_edge
#print axioms Erdos151.Order67.Master.no_chain
#print axioms Erdos151.Order67.Master.circulant_free
#print axioms Erdos151.Order67.Master.search67
#print axioms Erdos151.Order67.Master.anchored
#print axioms Erdos151.Order67.Master.circulant_bound
#print axioms Erdos151.Order67.Master.upper67
#print axioms Erdos151.Order67.Master.exchange
#print axioms Erdos151.Order67.Master.outside_load
#print axioms Erdos151.Order67.Master.lightest_free
#print axioms Erdos151.Order67.Master.small_exterior
#print axioms Erdos151.Order67.Master.room26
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
#print axioms Erdos151.Order67.Master.dispatch
#print axioms Erdos151.Order67.Master.noObstruction
#print axioms Erdos151.Order67.Master.coreReduced
#print axioms Erdos151.Order67.Master.of_upper
#print axioms Erdos151.Order67.Master.master67
#print axioms Erdos151.Order67.Master.master67_of_safe25
#print axioms Erdos151.Order67.Master.bound53
