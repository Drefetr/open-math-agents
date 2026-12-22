import Order67ThirteenHighTwelveNoEightNineAExteriorLeafPATerminal
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourALowExclusive

/-! A P-leaf terminal selects exactly four A highs and has exclusive retained lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_a_leaf_terminal_four_a_exclusive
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
      ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 ∧
      (∀ y ∈ H \ J, y ≠ a → bareContacts G (J ∩ H) y = 2 ∧ bareContacts G J y = 2) ∧
      (∀ l ∈ J \ H, Bare G a l ∧ ∀ y ∈ H, y ≠ a → ¬ Bare G y l) := by
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hxJ,hExact⟩ :=
    rank_twelve_no_eight_nine_a_exterior_leaf_p_a_terminal c hH hAlpha hSpokes hA9
      hpH hp10 haH ha9 ha7 hap hxH hx7 hxA
  let T := J ∩ H
  let A := T.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := T \ A
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hxT : x ∈ T := mem_inter.mpr ⟨hxJ,hxH⟩
  have hxp : x ≠ p := by
    intro he
    subst x
    have hpCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
    omega
  have hpQ : p ∈ Q := by
    apply mem_sdiff.mpr
    refine ⟨hpT, ?_⟩
    intro hpA
    have := (mem_filter.mp hpA).2.1
    omega
  have hxQ : x ∈ Q := by
    apply mem_sdiff.mpr
    exact ⟨hxT, fun he => hxA (mem_filter.mp he).2⟩
  have hQ2 : 2 ≤ Q.card := by
    have hc := card_le_card (show ({p,x} : Finset (Fin 67)) ⊆ Q from by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      . exact hpQ
      . exact hxQ)
    simp [Ne.symm hxp] at hc
    exact hc
  have hA4lower := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes haH hJ hJ11 hWidth hRet hTotal
  change 4 ≤ A.card at hA4lower
  have hPartition : Q.card + A.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hA4 : A.card = 4 := by change T.card = 6 at hWidth; omega
  have hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := hA4
  have hL5 : (J \ H).card = 5 := by
    have hc := card_sdiff_add_card_inter J H
    omega
  have hAllOld : ∀ l ∈ J \ H, Bare G a l := by
    have he : (J \ H).filter (Bare G a) = J \ H := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change (J \ H).card ≤ bareContacts G (J \ H) a
      omega
    intro l hl
    exact (mem_filter.mp (he.symm ▸ hl)).2
  refine ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hxJ,hFour,hExact,?_⟩
  intro l hl
  refine ⟨hAllOld l hl, ?_⟩
  intro y hy hya
  exact rank_twelve_no_eight_nine_seven_terminal_four_a_low_exclusive c hH hAlpha hSpokes
    haH hJ hLocal hJ11 hWidth hRet hTotal hFour (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
    (hAllOld l hl) hy hya

#print axioms rank_twelve_no_eight_nine_a_leaf_terminal_four_a_exclusive
end Erdos151.Order67
