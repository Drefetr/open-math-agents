import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67PEmptyFourIsolatedNoTenSix

/-! A raw grade bound for the four isolated hubs. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_weighted_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {x : Fin 67} (hxH : x ∈ H) :
    let U := H.filter fun y => spokes G H y = 8
    2 * bareDegree G x + (if x ∈ U then 2 else 0) ≤ 18 + (7 - spokes G H x) := by
  intro U
  have hNoMixed (u : Fin 67) (hu : u ∈ H) (hu8 : spokes G H u = 8)
      (v : Fin 67) (hv : v ∈ H) (_ : spokes G H v ≠ 8) : ¬ Bare G u v :=
    fun h => hIso u hu hu8 v hv h.1
  by_cases hxU : x ∈ U
  · have hx8 := (mem_filter.mp hxU).2
    have hX : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
    simp [hxU]
    omega
  · have h10 : bareDegree G x ≤ 10 := by
      have h11 := four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH
      have h12 := four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
      have h13 := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have hh := (bare_degree_le_independence_number G x).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
      omega
    have h8 := hSpokes x hxH
    have hx8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
    by_cases hx7 : spokes G H x = 7
    · have hne : bareDegree G x ≠ 10 := fun hb =>
        four_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH hx7 hb
      simp [hxU]
      omega
    by_cases hx6 : spokes G H x = 6
    · have hne : bareDegree G x ≠ 10 := fun hb =>
        four_isolated_no_ten_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH hx6 hb
      simp [hxU]
      omega
    simp [hxU]
    omega

open Classical in
theorem four_isolated_double_raw_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    2 * (∑ x ∈ I, bareDegree G x) + 2 * (I ∩ U).card ≤
      10 * I.card + 8 * (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
  intro U
  let S := I ∩ H
  let k := (I ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hEach (x : Fin 67) (hx : x ∈ S) :
      2 * bareDegree G x + (if x ∈ U then 2 else 0) ≤ 18 + (7 - spokes G H x) :=
    four_isolated_weighted_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso (mem_inter.mp hx).2
  have hSum := sum_le_sum hEach
  have hSel : S.filter (fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    ← mul_sum] at hSum
  change 2 * (∑ x ∈ S, bareDegree G x) + k * 2 ≤ S.card * 18 + δ at hSum
  have hL := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change 2 * (∑ x ∈ I, bareDegree G x) + 2 * k ≤ 10 * I.card + 8 * S.card + δ
  omega

#print axioms four_isolated_weighted_grade
#print axioms four_isolated_double_raw_budget
end Erdos151.Order67.FourMarkedRanks
