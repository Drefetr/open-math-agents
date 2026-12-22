import Order67PEmptyFiveMixedEOneIncidence
import Order67PEmptyFiveMixedEOneNoA

/-! One exceptional hub forces a type-A high. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_mixed_one_exceptional_noA_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∃ u ∈ U, ∃ p ∈ X, Bare G u p) →
    (U.filter (fun x => bareDegree G x = 8)).card = 1 →
    (∀ a ∈ H, ¬ (bareDegree G a = 10 ∧ spokes G H a = 7)) → False := by
  intro U X hMixed he hNoA
  refine noP_five_mixed_one_exceptional_low_caps_impossible
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed he ?_
  intro u hu p hp hup
  obtain ⟨J,_,hJ,_,hpJ,huJ,_,_,hJU,_,_,_,_,hRet,hCap⟩ :=
    noP_five_mixed_one_exceptional_noA_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hMixed he hNoA hu hp hup
  exact ⟨J,hJ,hpJ,huJ,hJU,hRet,fun x hxH hxJ =>
    hCap x hxJ (fun h => hxH (h.symm ▸ (mem_filter.mp hu).1))⟩

#print axioms noP_five_mixed_one_exceptional_noA_impossible
end Erdos151.Order67.ThirteenHighThirteen
