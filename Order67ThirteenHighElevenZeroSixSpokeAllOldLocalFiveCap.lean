import Order67ThirteenHighElevenZeroSixSpokeAllOldLocalDegree

/-! The local (9,5) row has only two units of effective-cap slack. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_all_old_grade_nine_five_local_row_effective_interval
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd5 : spokes G H d = 5)
    (hLocal : OrdinaryLocal G (bareRow G d)) :
    52 ≤ effective G (bareRow G d) ∧ effective G (bareRow G d) ≤ 54 := by
  let A := bareRow G d
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent d
  have hACard : A.card = 9 := (TwelveHighUpper.bare_row_card d).trans hd9
  have hHigh : (A ∩ H).card = 4 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change (A ∩ H).card + spokes G H d = bareDegree G d at h
    rw [hd5,hd9] at h
    omega
  have hLow : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hFloor : 52 ≤ effective G A :=
    effective_floor_at_local_nine c.fourFree c.no14 hA hLocal hACard
  have hRawCap := c.raw_partition_bound A
  change (∑ x ∈ A, bareDegree G x) ≤ 5 * (A \ H).card +
    ∑ x ∈ A ∩ H, bareDegree G x at hRawCap
  have hHi := sum_le_sum (s := A ∩ H) (g := fun _ => 9)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi
  rw [hLow] at hRawCap
  rw [hHigh] at hHi
  have hdNotA : d ∉ A := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hRootContacts : bareContacts G A d = 9 := by
    change (A.filter (Bare G d)).card = 9
    rw [(filter_eq_self (s := A)).mpr (fun x hx => (mem_filter.mp hx).2),hACard]
  have hEx := single_le_sum (s := univ \ A)
    (f := fun x => bareContacts G A x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ d,hdNotA⟩)
  change bareContacts G A d - 2 ≤ ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hEx
  rw [hRootContacts] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hA
  change (∑ x ∈ A, bareDegree G x) = effective G A +
    ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
  have hTotalCap : (∑ x ∈ A, bareDegree G x) ≤ 61 := by omega
  rw [hRaw] at hTotalCap
  constructor
  · change 52 ≤ effective G A
    exact hFloor
  · change effective G A ≤ 54
    omega

#print axioms rank_eleven_all_old_grade_nine_five_local_row_effective_interval
end Erdos151.Order67
