import Order67ThirteenHighTenSelectedMateDeltaFiveRootPrivateLowSuccessorRound4
import Order67AtMostFiveHighCommon
/-! Replacing the retained low by the root creates an actual width-seven successor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v b : Fin 67}
open Classical in
theorem thirteen_ten_root_low_private_successor_shape_round4
    (hAlpha : G.indepNum = 10) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hLocal : OrdinaryLocal G J) (hbJ : b ∈ J) (hbH : b ∉ H)
    (hvH : v ∈ H) (hvb : Bare G v b) (hPriv : OrdinaryPrivateAt G J b v)
    (hJwidth : (J ∩ H).card = 6)
    (hRaw : (∑ t ∈ J, bareDegree G t) = 69)
    (hb5 : bareDegree G b = 5) (hv9 : bareDegree G v = 9) :
    let I := insert v (J.erase b)
    G.IsIndepSet I ∧ I.card = 10 ∧ OrdinaryLocal G I ∧
      (I ∩ H).card = 7 ∧ (∑ t ∈ I, bareDegree G t) = 73 ∧
      (∀ r, OrdinaryPrivateAt G J b r → r = v) := by
  let I := insert v (J.erase b)
  have hSwap := Erdos151.Order67.AtMostFiveHigh.swap_one hJ hbJ hPriv
  have hIind : G.IsIndepSet I := hSwap.1
  have hI10 : I.card = 10 := by change (insert v (J.erase b)).card = 10; omega
  have hIloc := ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hvOld : v ∉ J := hPriv.1
  have hvInt : v ∉ J ∩ H := fun h => hvOld (mem_inter.mp h).1
  have hIhigh : I ∩ H = insert v (J ∩ H) := by
    ext r
    simp only [I,mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨ hr | ⟨ hrb,hrJ⟩,hrH⟩
      · exact Or.inl hr
      · exact Or.inr ⟨ hrJ,hrH⟩
    · rintro (hr | ⟨ hrJ,hrH⟩)
      · subst r; exact ⟨ Or.inl rfl,hvH⟩
      · have hrb : r ≠ b := by intro he; subst r; exact hbH hrH
        exact ⟨ Or.inr ⟨ hrb,hrJ⟩,hrH⟩
  have hWidth : (I ∩ H).card = 7 := by
    rw [hIhigh,card_insert_of_notMem hvInt,hJwidth]
  have hvErase : v ∉ J.erase b := fun he => hvOld (mem_of_mem_erase he)
  have hRawErase := sum_erase_add J (fun t => bareDegree G t) hbJ
  have hRawI : (∑ t ∈ I, bareDegree G t) = 73 := by
    change (∑ t ∈ insert v (J.erase b), bareDegree G t) = 73
    rw [sum_insert hvErase]
    omega
  have hUnique (r : Fin 67) (hr : OrdinaryPrivateAt G J b r) : r = v := by
    by_contra hne
    have hvr := hLocal.2 b hbJ v r hPriv hr (Ne.symm hne)
    exact hvb.2 ⟨ r,hvr.symm,hr.2.1⟩
  exact ⟨ hIind,hI10,hIloc,hWidth,hRawI,hUnique⟩
#print axioms thirteen_ten_root_low_private_successor_shape_round4
end
end Erdos151.Order67.ElevenHighThirteen
