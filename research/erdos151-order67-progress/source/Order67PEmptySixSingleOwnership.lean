import Order67PEmptySixOneDoubleSkeleton

/-! Selected singles account for all omitted hubs at equality. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_selected_singles_own_omitted_hubs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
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
    have h1 := (noP_six_all_hubs_grade_nine_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount y hyH hy8).2.1
    omega
  have hh := sum_le_sum hUpper
  rw [sum_const,smul_eq_mul,mul_one,hTotal] at hh
  refine ⟨hh,?_⟩
  intro hEq x hx
  have hExact := (sum_eq_sum_iff_of_le hUpper).mp (by
    rw [sum_const,smul_eq_mul,mul_one]
    exact hTotal.trans hEq)
  exact (hExact x hx).ge

#print axioms noP_six_selected_singles_own_omitted_hubs
end Erdos151.Order67.ThirteenHighThirteen