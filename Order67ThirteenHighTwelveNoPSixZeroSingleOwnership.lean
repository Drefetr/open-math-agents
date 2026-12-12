import Order67ThirteenHighTwelveNoPSixZeroLeafGrades

/-! Selected singles account for all omitted hubs at equality. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_selected_singles_own_omitted_hubs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    (hJ : G.IsIndepSet J) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := X.filter fun x => bareContacts G U x = 1
    let L := U \ J
    let T := J ∩ S
    T.card ≤ L.card ∧ (T.card = L.card → ∀ x ∈ L, 1 ≤ bareContacts G T x) := by
  intro U X S L T
  have hTH : T ⊆ H := inter_subset_right.trans ((filter_subset _ _).trans sdiff_subset)
  have hEach (p : Fin 67) (hp : p ∈ T) : bareContacts G L p = 1 := by
    obtain ⟨hpJ,hpS⟩ := mem_inter.mp hp
    have h1 := (mem_filter.mp hpS).2
    have he : L.filter (Bare G p) = U.filter (Bare G p) := by
      apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
      intro y hy
      obtain ⟨hyU,hpy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyU,fun hyJ => hJ hpJ hyJ hpy.1.ne hpy.1⟩,hpy⟩
    change (L.filter (Bare G p)).card = 1
    rw [he]
    exact h1
  have hTotal : (∑ p ∈ T, bareContacts G L p) = T.card := by
    rw [sum_congr rfl hEach,sum_const,smul_eq_mul,mul_one]
  rw [sum_bareContacts_comm T L] at hTotal
  have hUpper (y : Fin 67) (hy : y ∈ L) : bareContacts G T y ≤ 1 := by
    obtain ⟨hyH,hy8⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    have hh : bareContacts G T y ≤ bareContacts G H y := card_le_card (filter_subset_filter _ hTH)
    have h1 := (rank_twelve_no_p_six_all_marks_pure_of_no_exception ctx hH hAlpha hP hNoException y hyH hy8).2.1
    omega
  have hh := sum_le_sum hUpper
  rw [sum_const,smul_eq_mul,mul_one,hTotal] at hh
  refine ⟨hh,?_⟩
  intro hEq x hx
  have hExact := (sum_eq_sum_iff_of_le hUpper).mp (by
    rw [sum_const,smul_eq_mul,mul_one]
    exact hTotal.trans hEq)
  exact (hExact x hx).ge

#print axioms rank_twelve_no_p_six_zero_selected_singles_own_omitted_hubs
end Erdos151.Order67