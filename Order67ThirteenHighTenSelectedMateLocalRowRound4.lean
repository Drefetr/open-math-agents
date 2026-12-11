import Order67ThirteenHighTenLunaSelectedCenter
/-! Actual local high row at a selected (9,5) center. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
open Classical in
theorem thirteen_ten_local_y_actual_high_row_sum_ge_34_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    {y : Fin 67} (hyGrade : bareDegree G y = 9)
    (hySpokes : spokes G H y = 5)
    (hLocal : OrdinaryLocal G (bareRow G y)) :
    (bareRow G y ∩ H).card = 4 ∧
      34 ≤ ∑ x ∈ bareRow G y ∩ H, bareDegree G x := by
  let A := bareRow G y
  let S := A ∩ H
  have hAcard : A.card = 9 := (bare_row_card y).trans hyGrade
  have hAind : G.IsIndepSet A := bare_row_independent y
  have hCenterAbsent : y ∉ A := by
    intro hyA
    exact (Finset.mem_filter.mp hyA).2.1.ne rfl
  have hCenterContacts : bareContacts G A y = 9 := by
    have hFilter : A.filter (Erdos151.Order67.Bare G y) = A := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    change (A.filter (Erdos151.Order67.Bare G y)).card = 9
    rw [hFilter, hAcard]
  have hFloor : 52 ≤
      (∑ z ∈ univ \ A, min (bareContacts G A z) 2) :=
    Erdos151.Order67.effective_floor_at_local_nine hG hNo14 hAind hLocal hAcard
  have hRaw := bareDegree_sum_eq_effective_add_excess hAind
  have hCenterExcess :
      7 ≤ ∑ z ∈ univ \ A, (bareContacts G A z - 2) := by
    have hOne := single_le_sum (s := univ \ A)
      (f := fun z => bareContacts G A z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ y, hCenterAbsent⟩)
    rw [hCenterContacts] at hOne
    exact hOne
  have hRawLower : 59 ≤ ∑ x ∈ A, bareDegree G x := by
    rw [bareDegree_sum_eq_effective_add_excess hAind]
    omega
  have hCut := Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y
  have hCut' : S.card + spokes G H y = bareDegree G y := by
    simpa [S, A] using hCut.1
  have hScard : S.card = 4 := by
    rw [hyGrade, hySpokes] at hCut'
    omega
  have hLowCard : (A \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter A H
    have hScard' : (A ∩ H).card = 4 := by simpa [S] using hScard
    rw [hAcard, hScard'] at hPart
    omega
  have hLowSum : (∑ x ∈ A \ H, bareDegree G x) ≤ 25 := by
    have h := sum_le_sum (s := A \ H)
      (fun x hx => hLow x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm, hLowCard] using h
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ A from inter_subset_left)
  have hSplit' : (∑ x ∈ A \ H, bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ A, bareDegree G x := by
    simpa [S, sdiff_inter_self_left, add_comm] using hSplit
  change S.card = 4 ∧ 34 ≤ ∑ x ∈ S, bareDegree G x
  refine ⟨hScard, ?_⟩
  omega


#print axioms thirteen_ten_local_y_actual_high_row_sum_ge_34_round4
end Erdos151.Order67.ElevenHighThirteen
