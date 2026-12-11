import Order67ThirteenHighElevenMultipleHubTwoSmallCommonGrade
/-! A small-spoke hub makes the other hub's row too sparse. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_small_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q ≤ 4)
    (hpq : p ≠ q) : False := by
  let B := bareRow G q
  let T := H.filter (Bare G q)
  let C := (H.filter (Bare G p)).filter (Bare G q)
  obtain ⟨hq4eq,hCeq,_,_⟩ := rank_eleven_two_hubs_small_overlap_saturation c hH hAlpha hM2 hpH hp11 hp2 hqH hq11 hq4 hpq
  change C.card + spokes G H p = 7 at hCeq
  have hC5 : 5 ≤ C.card := by omega
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card q).trans hq11
  have hEq : B ∩ H = T := by ext x; simp [B,T,bareRow,and_comm]
  have hT7 : T.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    change (B ∩ H).card + spokes G H q = bareDegree G q at hh
    rw [hEq,hq11,hq4eq] at hh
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
  have hCsum : (∑ x ∈ C, bareDegree G x) = 8 * C.card := by
    calc
      _ = ∑ _x ∈ C, (8 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact rank_eleven_two_hubs_small_common_grade_eight c hH hAlpha hM2 hpH hp11 hp2 hqH hq11 hq4 hpq hx
      _ = 8 * C.card := by simp [Nat.mul_comm]
  have hEach (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 10 := by
    have hxH := (mem_filter.mp hx).1
    have hxle : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hxne : bareDegree G x ≠ 11 := by
      intro he
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hqH hq11 hxH he (mem_filter.mp hx).2
    omega
  have hRest := sum_le_sum (s := T \ C) (fun x hx => hEach x (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul] at hRest
  have hHighSplit := sum_sdiff (f := bareDegree G) hCsub
  have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 60 := by omega
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow4] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left,hEq] at hSplit
  have hRawUpper : (∑ x ∈ B, bareDegree G x) ≤ 80 := by omega
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent q
  have hBLocal := ordinary_local_of_maximum_independent hBInd (hB11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hBInd hBLocal hB11
  change 74 ≤ effective G B at hEff
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ q,hqB⟩)
  have hContact : bareContacts G B q = 11 := by
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (B.filter (Bare G q)).card = 11
    rw [he,hB11]
  rw [hContact] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ univ \ B, (bareContacts G B x - 2) at hRaw
  omega
#print axioms rank_eleven_two_hubs_small_impossible
end Erdos151.Order67
