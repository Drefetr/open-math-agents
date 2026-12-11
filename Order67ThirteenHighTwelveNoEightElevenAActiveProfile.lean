import Order67ThirteenHighTwelveNoEightElevenAExternalParity

/-! Every active non-P high is type (8,7) or (9,6) at ten A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_active_non_p_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hvq : Bare G v q) :
    (bareDegree G q = 8 ∧ spokes G H q = 7) ∨
      (bareDegree G q = 9 ∧ spokes G H q = 6) := by
  have hq5 := rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five c hH hAlpha hSpokes
    hvH hv9 hv7 hqH hvq
  have hq7 := hSpokes q hqH
  have hqCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hqH
  have hqNot10 : bareDegree G q ≠ 10 := by
    intro hq10
    have he := rank_twelve_no_eight_eleven_a_unique_grade_ten c hH hAlpha hSpokes hA11 hpH hp10 hqH hq10 hvH hv9 hv7
    exact hqp he.symm
  have hqNotR : ¬ (bareDegree G q = 9 ∧ spokes G H q = 5) := by
    intro h
    have hOdd := rank_twelve_no_eight_eleven_a_external_high_degree_odd c hH hAlpha hSpokes hA11
      hpH hp10 hqH hqp hqNotA hvH hv9 hv7
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    have hEq : bareContacts G H q = (bareRow G q ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hvq' : Bare G q v := ⟨hvq.1.symm, fun ⟨z, hqz, hvz⟩ => hvq.2 ⟨z, hvz, hqz⟩⟩
  have hvRow : v ∈ bareRow G q ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvq'⟩, hvH⟩
  have hHighPos : 1 ≤ (bareRow G q ∩ H).card := card_pos.mpr ⟨v, hvRow⟩
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hSmall : bareDegree G q ≤ 8 → spokes G H q = 7 := by
    intro hSmall
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
    have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvq⟩, hqH⟩)
    have hpJ := rank_twelve_no_eight_eleven_a_selected_low_grade_forces_p c hH hAlpha hSpokes hA11
      hpH hp10 hvH hv9 hv7 hqH hSmall hqJ hJ hLocal hJ11 hWidth hRet hTotal
    have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,q} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun z => 7 - spokes G H z)
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ, hpH⟩
          . exact mem_inter.mpr ⟨hqJ, hqH⟩)
      (by intros; omega)
    simp [Ne.symm hqp, hp5] at hPair
    omega
  by_cases hGrade : bareDegree G q ≤ 8
  . have hSpoke := hSmall hGrade
    left
    omega
  . have hq9 : bareDegree G q = 9 := by omega
    have hqNot7 : spokes G H q ≠ 7 := by
      intro he
      exact hqNotA (mem_filter.mpr ⟨hqH, hq9, he⟩)
    right
    constructor
    . exact hq9
    . have hqNot5 : spokes G H q ≠ 5 := fun he => hqNotR ⟨hq9, he⟩
      omega

#print axioms rank_twelve_no_eight_eleven_a_active_non_p_profile
end Erdos151.Order67
