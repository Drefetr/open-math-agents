import Order67ThirteenHighElevenMultipleHubThreeFourD
import Order67ThirteenHighElevenZeroUniqueFourAProbe
/-! General nonlocality of the nine-seven bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_nine_seven_bare_set_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (_hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ¬ OrdinaryLocal G (ManyHigh.bareRow G p) := by
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hLowCount : (B \ H).card = 7 := by
    have h := card_sdiff_add_card_inter B H
    omega
  have hContacts : bareContacts G B p = 9 := by
    change (B.filter (Bare G p)).card = 9
    have hFilter : B.filter (Bare G p) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hFilter, hB9]
  have hRawLow : (∑ x ∈ B \ H, bareDegree G x) ≤ 35 := by
    have hEach : ∀ x ∈ B \ H, bareDegree G x ≤ 5 := by
      intro x hx
      exact c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLowCount] at h
    omega
  have hRawHigh : (∑ x ∈ B ∩ H, bareDegree G x) ≤ 22 := by
    have hEach : ∀ x ∈ B ∩ H, bareDegree G x ≤ 11 := by
      intro x hx
      exact (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hWidth] at h
    omega
  have hRawSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ B ∩ H, bareDegree G x) =
    ∑ x ∈ B, bareDegree G x at hRawSplit
  have hRaw : (∑ x ∈ B, bareDegree G x) = effective G B +
      (∑ x ∈ univ \ B, (bareContacts G B x - 2)) := by
    exact bareDegree_sum_eq_effective_add_excess hB
  have hEx : 7 ≤ (∑ x ∈ univ \ B, (bareContacts G B x - 2)) := by
    have hSingle := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpNotB⟩)
    rw [hContacts] at hSingle
    exact hSingle
  intro hLocal
  have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  omega


#print axioms rank_eleven_nine_seven_bare_set_not_local
end Erdos151.Order67
