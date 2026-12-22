import Order67Generalisation13SwapRules
import Order67Generalisation13SwapStrict
import Order67Generalisation13SwapPrivateFibreLuna

/-! Exclusion of seven low bare neighbours at a grade-nine vertex in either remaining rank. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v : Fin 67}

theorem physical_fibre_facts (rt : Root G v) : FibreFacts G v := by
  refine ⟨fun _ ba _ ha => fibre_card_le_two rt ba ha,
    fun _ ba _ ha => fibre_card_le_inner rt ba ha,?_,
    fun _ ba _ ha _ hp _ ir ai pi => strict_shared rt ba ha hp ir ai pi⟩
  exact fun _ ba _ ha _ hp => fibre_nonbare_has_common_S_neighbor rt ba ha hp

theorem original_nine_seven_impossible (hG : G.CliqueFree 4) (hc : highCount G=13)
    (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10 ∨ G.indepNum=11) (x : Fin 67)
    (hx : bareDegree G x=9) (hs : 7≤(univ.filter fun y => Bare G x y ∧ bareDegree G y≤5).card) : False :=
  nine_seven_of_fibre_facts hG hc hn ha x hx hs physical_fibre_facts

#print axioms fibre_base_extensions
#print axioms fibre_nonbare_has_common_S_neighbor
#print axioms fibre_card_le_two
#print axioms fibre_card_le_inner
#print axioms physical_fibre_facts
#print axioms original_nine_seven_impossible
end Erdos151.Order67.G13.Swap
