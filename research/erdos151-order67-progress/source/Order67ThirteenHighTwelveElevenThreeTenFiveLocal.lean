import Order67ThirteenHighTwelveElevenThreeLargeOmissionProfiles

/-! A (10,5) high cannot have a local bare ten when its high spokes have low grade. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A (10,5) high with all five high spokes of grade at most nine has a
nonlocal bare ten. -/
theorem rank_twelve_ten_five_low_grade_spokes_bare_row_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5)
    (hGrades : ∀ x ∈ bareRow G w ∩ H, bareDegree G x ≤ 9) :
    ¬ OrdinaryLocal G (bareRow G w) := by
  intro hLocal
  let C := bareRow G w
  let S := C ∩ H
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hwC : w ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  change S.card + spokes G H w = bareDegree G w at hCut
  have hS5 : S.card = 5 := by omega
  have hHigh := sum_le_sum (s := S) hGrades
  rw [sum_const, smul_eq_mul, hS5] at hHigh
  have hLow := sum_le_sum (s := C \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter C H
  change (C \ H).card + S.card = C.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show C ∩ H ⊆ C from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ C \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hwC⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
  have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
  omega

#print axioms rank_twelve_ten_five_low_grade_spokes_bare_row_not_local
end Erdos151.Order67
