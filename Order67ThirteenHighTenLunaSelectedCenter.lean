import Mathlib
import Order67BareEdges

/-! Finite low-count split for the four high spokes of a local `(9,5)` center.

The manuscript reduces the two degree-eight spoke counts to `{2,3}`, the two
degree-nine spoke counts to `[3,5]`, and their total to at least fourteen.
After ordering each pair, exactly these six profiles remain.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset

/-! The next lemma formalizes the first grade-count consequence at a local
`Y` center. Its premises make explicit the graph reductions needed upstream:
the four high spokes, grades in `{8,9}`, their sum floor, and the ordinary
budget bound of at most two degree-nine spokes. -/

theorem thirteen_ten_local_y_high_spokes_two_nines
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hS : S.card = 4)
    (hGradeLo : ∀ x ∈ S, 8 ≤ bareDegree G x)
    (hGradeHi : ∀ x ∈ S, bareDegree G x ≤ 9)
    (hSum : 34 ≤ ∑ x ∈ S, bareDegree G x)
    (hNineCap : (S.filter (fun x => bareDegree G x = 9)).card ≤ 2) :
    (S.filter (fun x => bareDegree G x = 9)).card = 2 ∧
    ∀ x ∈ S, bareDegree G x = 8 ∨ bareDegree G x = 9 := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  have hTerm (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x = 8 + (if x ∈ N then 1 else 0) := by
    have hlo := hGradeLo x hx
    have hhi := hGradeHi x hx
    by_cases hn : x ∈ N
    · have hb : bareDegree G x = 9 := (mem_filter.mp hn).2
      simp [N, hn, hb]
    · have hb : bareDegree G x ≠ 9 := by
        intro he
        exact hn (mem_filter.mpr ⟨hx, he⟩)
      simp [N, hn]
      omega
  have hSumEq : (∑ x ∈ S, bareDegree G x) = 8 * S.card + N.card := by
    have hNsub : N ⊆ S := filter_subset _ _
    have hNinter : S ∩ N = N := inter_eq_right.mpr hNsub
    calc
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (8 + (if x ∈ N then 1 else 0)) :=
        sum_congr rfl (fun x hx => hTerm x hx)
      _ = 8 * S.card + N.card := by
        simp [Finset.sum_add_distrib, Nat.mul_comm, hNinter]
  have hNlo : 2 ≤ N.card := by rw [hSumEq, hS] at hSum; omega
  have hNcap : N.card ≤ 2 := by simpa [N] using hNineCap
  have hNeq : N.card = 2 := by omega
  refine ⟨by simpa [N] using hNeq, ?_⟩
  intro x hx
  by_cases hn : x ∈ N
  · exact Or.inr (mem_filter.mp hn).2
  · left
    have hlo := hGradeLo x hx
    have hhi := hGradeHi x hx
    have hbne : bareDegree G x ≠ 9 := by
      intro he
      exact hn (mem_filter.mpr ⟨hx, he⟩)
    omega

#print axioms thirteen_ten_local_y_high_spokes_two_nines

/-! A second part of the same local-center reduction: once the two grade-nine
spokes are pure and the centered ordinary budget is at most nineteen, the two
grade-eight spokes each have ordinary degree at least eleven. -/

open Classical in
theorem thirteen_ten_local_y_grade_eight_spokes_degree_ge_eleven
    {G : SimpleGraph (Fin 67)} {S : Finset (Fin 67)}
    (hS : S.card = 4)
    (hGradeLo : ∀ x ∈ S, 8 ≤ bareDegree G x)
    (hGradeHi : ∀ x ∈ S, bareDegree G x ≤ 9)
    (hGradeSum : 34 ≤ ∑ x ∈ S, bareDegree G x)
    (hNineCap : (S.filter (fun x => bareDegree G x = 9)).card ≤ 2)
    (hNinePure : ∀ x ∈ S, bareDegree G x = 9 → G.degree x = 9)
    (hCenteredBudget :
      7 + (S.filter (fun x => bareDegree G x = 9)).card +
        (∑ x ∈ S, (13 - G.degree x)) ≤ 19) :
    ∀ x ∈ S, bareDegree G x = 8 → 11 ≤ G.degree x := by
  classical
  let N := S.filter (fun x => bareDegree G x = 9)
  have hTwo := thirteen_ten_local_y_high_spokes_two_nines
    hS hGradeLo hGradeHi hGradeSum hNineCap
  have hNcard : N.card = 2 := by simpa [N] using hTwo.1
  have hDefCap : (∑ x ∈ S, (13 - G.degree x)) ≤ 10 := by
    have h := hCenteredBudget
    rw [hNcard] at h
    omega
  intro x hx hx8
  by_contra hDegree
  have hxOrd : G.degree x ≤ 10 := by omega
  have hxNotN : x ∉ N := by
    intro hxN
    have hx9 := (mem_filter.mp hxN).2
    omega
  have hNsub : N ⊆ S.erase x := by
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hyx : y ≠ x := by
      intro he
      subst y
      exact hxNotN hy
    exact mem_erase.mpr ⟨hyx, hyS⟩
  have hNsum : (∑ y ∈ N, (13 - G.degree y)) = 8 := by
    have hEach : ∀ y ∈ N, 13 - G.degree y = 4 := by
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hy9 := (mem_filter.mp hy).2
      rw [hNinePure y hyS hy9]
    rw [sum_congr rfl hEach]
    simp [hNcard]
  have hNerase : 8 ≤ ∑ y ∈ S.erase x, (13 - G.degree y) := by
    rw [← hNsum]
    exact sum_le_sum_of_subset_of_nonneg hNsub (fun y hy hnot => Nat.zero_le _)
  have hSplit := sum_erase_add S (fun y => 13 - G.degree y) hx
  have hxDef : 3 ≤ 13 - G.degree x := by omega
  omega

#print axioms thirteen_ten_local_y_grade_eight_spokes_degree_ge_eleven

theorem thirteen_ten_selected_center_spoke_low_profiles
    {cp cq ca cb : ℕ}
    (hcpLo : 2 ≤ cp) (hcpHi : cp ≤ 3)
    (hcqLo : 2 ≤ cq) (hcqHi : cq ≤ 3)
    (hPairLo : 5 ≤ cp + cq) (hPairOrder : cp ≤ cq)
    (hcaLo : 3 ≤ ca) (hcaHi : ca ≤ 5)
    (hcbLo : 3 ≤ cb) (hcbHi : cb ≤ 5)
    (hSpokeOrder : ca ≤ cb)
    (hTotal : 14 ≤ cp + cq + ca + cb) :
    (cp, cq, ca, cb) = (2, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (2, 3, 5, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 3, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 4) ∨
    (cp, cq, ca, cb) = (3, 3, 4, 5) ∨
    (cp, cq, ca, cb) = (3, 3, 5, 5) := by
  interval_cases cp <;> interval_cases cq <;>
    interval_cases ca <;> interval_cases cb <;> simp_all

#print axioms thirteen_ten_selected_center_spoke_low_profiles

end Erdos151.Order67.ElevenHighThirteen
