import Order67ThirteenHighElevenMultipleHubThreeFourNoSevenCommonGrade
/-! A (3,4) hub pair must have a common seven-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_three_four_have_common_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) :
    ∃ s ∈ (H.filter (Bare G p)).filter (Bare G q), spokes G H s = 7 := by
  by_contra hNo
  push_neg at hNo
  let A := bareRow G p
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  obtain ⟨_,hCeq,hDefEq,hDefEach⟩ := rank_eleven_two_hubs_three_four_no_seven_overlap_saturation
    c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hNo
  change C.card + spokes G H p = 7 at hCeq
  change (∑ x ∈ S, (7 - spokes G H x)) + spokes G H p = 7 at hDefEq
  have hC4 : C.card = 4 := by omega
  have hSDef : (∑ x ∈ S, (7 - spokes G H x)) = 4 := by omega
  have hA11 : A.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hh
    rw [hEq,hp11,hp3] at hh
    omega
  have hLow3 : (A \ H).card = 3 := by
    have hh := card_sdiff_add_card_inter A H
    rw [hEq,hA11,hS8] at hh
    omega
  have hCsub : C ⊆ S := filter_subset _ _
  have hRestCard : (S \ C).card = 4 := by
    have hh := card_sdiff_add_card_inter S C
    rw [inter_eq_right.mpr hCsub,hS8,hC4] at hh
    omega
  have hCDef : (∑ x ∈ C, (7 - spokes G H x)) = 4 := by
    calc
      _ = ∑ _x ∈ C, (1 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact hDefEach x hx
      _ = 4 := by simp [hC4]
  have hDefSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hCsub
  have hRestDef : (∑ x ∈ S \ C, (7 - spokes G H x)) = 0 := by omega
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hRestGrade (x : Fin 67) (hx : x ∈ S \ C) : bareDegree G x ≤ 9 := by
    have hxS := (mem_sdiff.mp hx).1
    have hxH := (mem_filter.mp hxS).1
    have hxDef := single_le_sum (s := S \ C) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hxcap := c.spokesCap x hxH
    have hx7 : spokes G H x = 7 := by
      have hx7le : spokes G H x ≤ 7 := by
        by_contra hn
        have hi : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,by omega⟩⟩
        omega
      omega
    have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hxne11 : bareDegree G x ≠ 11 := by
      intro he
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hxH he (mem_filter.mp hxS).2
    have hxne10 : bareDegree G x ≠ 10 := by
      intro he
      have hh := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH he
      omega
    omega
  have hCSum : (∑ x ∈ C, bareDegree G x) = 32 := by
    calc
      _ = ∑ _x ∈ C, (8 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact rank_eleven_two_hubs_three_four_no_seven_common_grade_eight c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hNo hx
      _ = 32 := by simp [hC4]
  have hRest := sum_le_sum (s := S \ C) hRestGrade
  rw [sum_const,smul_eq_mul,hRestCard] at hRest
  have hHighSplit := sum_sdiff (f := bareDegree G) hCsub
  have hHigh : (∑ x ∈ S, bareDegree G x) ≤ 68 := by omega
  have hLow := sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow3] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hUpper : (∑ x ∈ A, bareDegree G x) ≤ 83 := by omega
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hALoc := ordinary_local_of_maximum_independent hAind (hA11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hAind hALoc hA11
  change 74 ≤ effective G A at hEff
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpqBare := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11
  have hqA : q ∉ A := fun h => hpqBare (mem_filter.mp h).2
  have hPairOut : ({p,q} : Finset (Fin 67)) ⊆ univ \ A := by simp [insert_subset_iff,hpA,hqA]
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  simp [hpq] at hEx
  have hpContact : bareContacts G A p = 11 := by
    have he : A.filter (Bare G p) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (A.filter (Bare G p)).card = 11
    rw [he,hA11]
  have hCsubContact : C ⊆ A.filter (Bare G q) := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxS).2⟩,(mem_filter.mp hx).2⟩
  have hqContact := card_le_card hCsubContact
  change C.card ≤ bareContacts G A q at hqContact
  rw [hpContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  omega
#print axioms rank_eleven_two_hubs_three_four_have_common_seven
end Erdos151.Order67
