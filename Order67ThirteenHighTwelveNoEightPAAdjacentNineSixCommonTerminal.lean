import Order67ThirteenHighTwelveNoEightPANineSixNoTwoDeficientEdges

/-! A P-A terminal selects all four other high neighbors of adjacent (9,6) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_p_a_adjacent_nine_six_common_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr9 : bareDegree G r = 9) (hr6 : spokes G H r = 6)
    (hqr : Bare G q r) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G a ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) a ∧ 7 ≤ bareContacts G J a ∧ p ∈ J ∧
      q ∉ J ∧ r ∉ J ∧ (bareRow G q ∩ H).erase r ⊆ J ∧
      (bareRow G r ∩ H).erase q ⊆ J := by
  have hqp : q ≠ p := by intro he; subst q; omega
  have hrp : r ≠ p := by intro he; subst r; omega
  have hqa : q ≠ a := by intro he; subst q; omega
  have hra : r ≠ a := by intro he; subst r; omega
  have hp5 := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
  have hForbid (z : Fin 67) (hzH : z ∈ H) (hzp : z ≠ p) (hz6 : spokes G H z ≤ 6) : z ∉ J := by
    intro hzJ
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,z} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun t => 7 - spokes G H t)
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ,hpH⟩
          . exact mem_inter.mpr ⟨hzJ,hzH⟩)
      (by intros; omega)
    simp [Ne.symm hzp] at hPair
    omega
  have hqJ := hForbid q hqH hqp (by omega)
  have hrJ := hForbid r hrH hrp (by omega)
  have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH ha9 ha7 hap hJ hLocal hJ11 hWidth hKeep hRet
  have hRemain (z w : Fin 67) (hzH : z ∈ H) (hz9 : bareDegree G z = 9)
      (hz6 : spokes G H z = 6) (hzJ : z ∉ J) (hza : z ≠ a)
      (hwH : w ∈ H) (hwJ : w ∉ J) (hzw : Bare G z w) :
      (bareRow G z ∩ H).erase w ⊆ J := by
    let E := (J ∩ H).filter (Bare G z)
    let F := H.filter (Bare G z)
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hEq : bareContacts G H z = (bareRow G z ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext t; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    have hF3 : F.card = 3 := by change bareContacts G H z = 3; omega
    have hwF : w ∈ F := mem_filter.mpr ⟨hwH,hzw⟩
    have hFe2 : (F.erase w).card = 2 := by rw [card_erase_of_mem hwF, hF3]
    have hEsub : E ⊆ F.erase w := by
      intro t ht
      have htJ := (mem_inter.mp (mem_filter.mp ht).1).1
      have htw : t ≠ w := fun he => hwJ (he ▸ htJ)
      exact mem_erase.mpr ⟨htw, mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩⟩
    have hE2 : 2 ≤ E.card := hShort.2 z (mem_sdiff.mpr ⟨hzH,hzJ⟩) hza
    have heq : E = F.erase w := eq_of_subset_of_card_le hEsub (by omega)
    intro t ht
    have htF : t ∈ F.erase w := by
      apply mem_erase.mpr
      refine ⟨(mem_erase.mp ht).1, ?_⟩
      have htRow := (mem_erase.mp ht).2
      exact mem_filter.mpr ⟨(mem_inter.mp htRow).2,(mem_filter.mp (mem_inter.mp htRow).1).2⟩
    have htE : t ∈ E := heq.symm ▸ htF
    exact (mem_inter.mp (mem_filter.mp htE).1).1
  have hrq : Bare G r q := ⟨hqr.1.symm, fun ⟨t, hrt, hqt⟩ => hqr.2 ⟨t, hqt, hrt⟩⟩
  exact ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hqJ,hrJ,
    hRemain q r hqH hq9 hq6 hqJ hqa hrH hrJ hqr,
    hRemain r q hrH hr9 hr6 hrJ hra hqH hqJ hrq⟩

#print axioms rank_twelve_no_eight_p_a_adjacent_nine_six_common_terminal
end Erdos151.Order67
