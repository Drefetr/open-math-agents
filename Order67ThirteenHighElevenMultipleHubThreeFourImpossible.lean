import Order67ThirteenHighElevenMultipleHubThreeFourNoCommonTen
/-! A (3,4) pair of degree-eleven hubs is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_three_four_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) : False := by
  obtain ⟨s,hs,hs7⟩ := rank_eleven_two_hubs_three_four_have_common_seven c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq
  let B := bareRow G q
  let T := H.filter (Bare G q)
  let C := (H.filter (Bare G p)).filter (Bare G q)
  have hC6 : 6 ≤ C.card := rank_eleven_three_four_common_seven_overlap_six c hH hAlpha hpH hp11 hp3 hqH hq11 hq4 hpq hs hs7
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card q).trans hq11
  have hEq : B ∩ H = T := by ext x; simp [B,T,bareRow,and_comm]
  have hT7 : T.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    change (B ∩ H).card + spokes G H q = bareDegree G q at hh
    rw [hEq,hq11,hq4] at hh
    omega
  have hLow4 : (B \ H).card = 4 := by
    have hh := card_sdiff_add_card_inter B H
    rw [hEq,hB11,hT7] at hh
    omega
  have hCsub : C ⊆ T := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have hCTcard : (T \ C).card + C.card = 7 := by
    have hh := card_sdiff_add_card_inter T C
    rw [inter_eq_right.mpr hCsub,hT7] at hh
    exact hh
  have hEach (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 10 := by
    have hxH := (mem_filter.mp hx).1
    have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hxne : bareDegree G x ≠ 11 := by
      intro he
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hqH hq11 hxH he (mem_filter.mp hx).2
    omega
  have hCommonGrade (x : Fin 67) (hx : x ∈ C) : bareDegree G x ≤ 9 := by
    have hxT := hCsub hx
    have hxle := hEach x hxT
    have hxne : bareDegree G x ≠ 10 := by
      intro he
      exact rank_eleven_three_four_no_common_ten c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hs hs7 hx he
    omega
  have hCSum := sum_le_sum (s := C) hCommonGrade
  rw [sum_const,smul_eq_mul] at hCSum
  have hRest := sum_le_sum (s := T \ C) (fun x hx => hEach x (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul] at hRest
  have hHighSplit := sum_sdiff (f := bareDegree G) hCsub
  have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 64 := by omega
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow4] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hUpper : (∑ x ∈ B, bareDegree G x) ≤ 84 := by omega
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent q
  have hBLocal := ordinary_local_of_maximum_independent hBInd (hB11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hBInd hBLocal hB11
  change 74 ≤ effective G B at hEff
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hpqNo := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hqH hq11 hpH hp11
  have hpB : p ∉ B := fun h => hpqNo (mem_filter.mp h).2
  have hPairOut : ({q,p} : Finset (Fin 67)) ⊆ univ \ B := by simp [insert_subset_iff,hqB,hpB]
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G B x - 2)
    hPairOut (fun _ _ _ => Nat.zero_le _)
  simp [Ne.symm hpq] at hEx
  have hqContact : bareContacts G B q = 11 := by
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (B.filter (Bare G q)).card = 11
    rw [he,hB11]
  have hCsubContact : C ⊆ B.filter (Bare G p) := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,(mem_filter.mp hxS).2⟩
  have hpContact := card_le_card hCsubContact
  change C.card ≤ bareContacts G B p at hpContact
  rw [hqContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ univ \ B, (bareContacts G B x - 2) at hRaw
  omega
#print axioms rank_eleven_two_hubs_three_four_impossible
end Erdos151.Order67
