import Order67ThirteenHighTwelveNoEightNineASevenExteriorLeafMate

/-! A P-A terminal with an exterior leaf has exact omitted-high contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_exterior_leaf_p_a_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hxH : x ∈ H) (hx7 : spokes G H x = 7)
    (hxA : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G a ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a ∧ p ∈ J ∧ x ∈ J ∧
      (∀ y ∈ H \ J, y ≠ a → bareContacts G (J ∩ H) y = 2 ∧ bareContacts G J y = 2) := by
  have hLeaf := rank_twelve_no_eight_nine_a_seven_exterior_leaf_mate c hH hAlpha hSpokes hA9
    hpH hp10 hxH hx7 hxA
  have hx8 := hLeaf.1
  have hxOne : bareContacts G H x ≤ 1 := by omega
  have hxp : x ≠ p := by intro h; subst x; omega
  have hxa : x ≠ a := by intro h; subst x; omega
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  have hxJ := rank_twelve_no_eight_p_a_terminal_selects_low_high_degree c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet hxH hxa hxOne
  have hOther : ∀ z ∈ (J ∩ H).erase p, bareDegree G z ≤ 9 := by
    intro z hz
    have hzH := (mem_inter.mp (mem_of_mem_erase hz)).2
    have hzp := (mem_erase.mp hz).1
    have hCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    by_contra hn
    have hz10 : bareDegree G z = 10 := by omega
    have he := rank_twelve_no_eight_nine_a_unique_grade_ten c hH hAlpha hSpokes hA9 hpH hp10 hzH hz10
    exact hzp he.symm
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet
  refine ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hxJ,?_⟩
  intro y hy hya
  have hLow := hShort.2 y hy hya
  have hUpper := rank_twelve_no_eight_a_terminal_ten_and_eight_no_extra_excess c hJ hLocal hJ11 hWidth hRet hTotal
    hpH hpJ hp10 hxH hxJ (by omega) hxp hOther (mem_sdiff.mp hy).2 hya
  have hMono : bareContacts G (J ∩ H) y ≤ bareContacts G J y :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  omega

#print axioms rank_twelve_no_eight_nine_a_exterior_leaf_p_a_terminal
end Erdos151.Order67
