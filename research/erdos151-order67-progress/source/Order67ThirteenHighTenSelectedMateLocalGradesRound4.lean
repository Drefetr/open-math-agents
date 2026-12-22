import Order67ThirteenHighTenSelectedMateLocalRowRound4
/-! Grade distribution on the actual local (9,5) center row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_local_y_actual_row_grade_profile_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y u : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hLocal : OrdinaryLocal G (bareRow G y))
    (huH : u ∈ H) (hyu : Bare G y u) (huSmall : bareDegree G u ≤ 8) :
    let S := bareRow G y ∩ H
    S.card = 4 ∧ 34 ≤ (∑ x ∈ S, bareDegree G x) ∧
      (∀ x ∈ S, 7 ≤ bareDegree G x) ∧
      2 ≤ (S.filter (fun x => bareDegree G x = 9)).card ∧
      (bareDegree G u = 7 → ∀ x ∈ S, x ≠ u → bareDegree G x = 9) := by
  let S := bareRow G y ∩ H
  let N := S.filter (fun x => bareDegree G x = 9)
  obtain ⟨hS4,hSum⟩ := thirteen_ten_local_y_actual_high_row_sum_ge_34_round4 hG hNo14 hLow hy9 hy5 hLocal
  change S.card = 4 at hS4
  change 34 ≤ (∑ x ∈ S, bareDegree G x) at hSum
  have huS : u ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hyu⟩,huH⟩
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := hGrade x (mem_inter.mp hx).2
  have hLower (x : Fin 67) (hx : x ∈ S) : 7 ≤ bareDegree G x := by
    have hRest := sum_le_sum (s := S.erase x) (fun z hz => hEach z (mem_of_mem_erase hz))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hS4] at hRest
    have hSplit := sum_erase_add (s := S) (f := bareDegree G) hx
    omega
  have hTerm (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 8 + (if x ∈ N then 1 else 0) := by
    by_cases hxN : x ∈ N
    · have he : bareDegree G x = 9 := (mem_filter.mp hxN).2
      simp [hxN,he]
    · have hne : bareDegree G x ≠ 9 := fun he => hxN (mem_filter.mpr ⟨hx,he⟩)
      have hh := hEach x hx
      simp [hxN]
      omega
  have hNbound := sum_le_sum (s := S) hTerm
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hNbound
  have hNinter : S ∩ N = N := inter_eq_right.mpr (filter_subset _ _)
  simp [hS4,hNinter] at hNbound
  have hN2 : 2 ≤ N.card := by omega
  have hSeven (hu7 : bareDegree G u = 7) (x : Fin 67) (hx : x ∈ S) (hxu : x ≠ u) : bareDegree G x = 9 := by
    have hRest := sum_le_sum (s := S.erase u) (fun z hz => hEach z (mem_of_mem_erase hz))
    rw [sum_const,smul_eq_mul,card_erase_of_mem huS,hS4] at hRest
    have hSplit := sum_erase_add (s := S) (f := bareDegree G) huS
    have hRestEq : (∑ z ∈ S.erase u, bareDegree G z) = 27 := by omega
    have hEq : (∑ z ∈ S.erase u, bareDegree G z) = ∑ _z ∈ S.erase u, (9 : ℕ) := by
      simp [card_erase_of_mem huS,hS4,hRestEq]
    have hAll := (sum_eq_sum_iff_of_le (fun z hz => hEach z (mem_of_mem_erase hz))).mp hEq
    exact hAll x (mem_erase.mpr ⟨hxu,hx⟩)
  change S.card = 4 ∧ 34 ≤ (∑ x ∈ S, bareDegree G x) ∧
    (∀ x ∈ S, 7 ≤ bareDegree G x) ∧ 2 ≤ N.card ∧
    (bareDegree G u = 7 → ∀ x ∈ S, x ≠ u → bareDegree G x = 9)
  exact ⟨hS4,hSum,hLower,hN2,hSeven⟩
#print axioms thirteen_ten_local_y_actual_row_grade_profile_round4
end
end Erdos151.Order67.ElevenHighThirteen
