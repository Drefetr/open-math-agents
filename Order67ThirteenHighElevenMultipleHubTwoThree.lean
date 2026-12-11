import Order67ThirteenHighElevenMultipleHubNoCommonA
/-! Two three-spoke eleven hubs exceed their common-neighbor deficit allowance. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_three_spoke_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq3 : spokes G H q = 3)
    (hpq : p ≠ q) : False := by
  let A := bareRow G p
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEq : A ∩ H = S := by ext x; simp [A,S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq] at hHub
  have hCommon := rank_eleven_grade_eleven_common_contacts_lower c hH hAlpha hpH hp11 hqH hq11
  rw [hM2,hp3,hq3] at hCommon
  have hC5 : 5 ≤ C.card := by
    change 11 ≤ C.card + 3 + 3 at hCommon
    omega
  have hEach (s : Fin 67) (hs : s ∈ C) : 1 ≤ 7 - spokes G H s := by
    have hsS := (mem_filter.mp hs).1
    have hsq := (mem_filter.mp hs).2
    have hsH := (mem_filter.mp hsS).1
    have hps := (mem_filter.mp hsS).2
    have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
    have hsq' : Bare G s q := ⟨hsq.1.symm, fun ⟨z,hzs,hzq⟩ => hsq.2 ⟨z,hzq,hzs⟩⟩
    have hsCap : spokes G H s ≤ 7 := by
      have hh := c.spokesCap s hsH
      by_contra hn
      have hi : 0 < (isolates G H).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨hsH,by omega⟩⟩
      omega
    by_contra hn
    have hs7 : spokes G H s = 7 := by omega
    have hsLe : bareDegree G s ≤ 11 := (bare_degree_le_independence_number G s).trans (le_of_eq hAlpha)
    have hsNe11 : bareDegree G s ≠ 11 := by
      intro he
      exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hsH he hps
    have hsNe10 : bareDegree G s ≠ 10 := by
      intro he
      have hc := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hsH he
      omega
    let B := bareRow G s
    have hpB : p ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
    have hqB : q ∈ B ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq'⟩,hqH⟩
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ B ∩ H := by simp [insert_subset_iff,hpB,hqB]
    have hCard := card_le_card hPair
    have hTwo : 2 ≤ (B ∩ H).card := by simpa [hpq] using hCard
    have hCut := (bare_row_cut (G := G) (H := H) s).1
    change (B ∩ H).card + spokes G H s = bareDegree G s at hCut
    have hs9 : bareDegree G s = 9 := by omega
    exact rank_eleven_no_common_nine_seven_of_deficit_eight c hH hAlpha hsH hs9 hs7 hpH (by omega) hsp hqH hsq' hpq (by omega)
  have hSum := sum_le_sum (s := C) (f := fun _ => (1 : ℕ)) hEach
  simp only [sum_const,smul_eq_mul,one_mul] at hSum
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    (filter_subset (Bare G q) S) (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ C, (7 - spokes G H x)) ≤ ∑ x ∈ S, (7 - spokes G H x) at hSub
  omega
#print axioms rank_eleven_two_three_spoke_hubs_impossible
end Erdos151.Order67
