import Order67ThirteenHighElevenZeroGradeEightSixSpokes
import Order67DominatingEightPrivate

/-! Low eight-sets cannot retain five spokes of an omitted high when the high grade is at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts oneContact)

open Classical in
theorem rank_eleven_grade_eight_no_low_eight_near_high
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hI8 : I.card = 8) (hLow : I ⊆ lows H)
    (hr : 5 ≤ ordinaryContacts G I u) : False := by
  have huI : u ∉ I := fun h => (mem_sdiff.mp (hLow h)).2 hu
  have hLoc : OrdinaryLocal G I := by
    by_contra hn
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hn
    have hJ9 : J.card = 9 := by rw [hStep.size,hI8]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidth := enlargement_chain_high_count (H := H) hChain
    have hI0 := AtMostFiveHigh.low_inter_empty hLow
    rw [hI0,card_empty] at hWidth
    exact rank_eleven_grade_eight_no_nine_with_two_highs c hAlpha hGrade hJ hJ9 (by omega)
  have hNoSafe : ¬ ∃ X : Finset (Fin 67), 14 ≤ X.card ∧ Safe G X :=
    fun ⟨X,hX,hS⟩ => by have := c.no14 X hS; omega
  have hDeg := sum_le_sum (s := I) (g := fun _ => 13)
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  rw [sum_const,smul_eq_mul,hI8] at hDeg
  have hCard := ordinary_private_budget_of_local (P := ∅) c.fourFree hLoc (by simp) (by simp)
  simp [hI8] at hCard
  let W := univ \ I
  let Q := (oneContact G I W).card
  change Q ≤ 16 at hCard
  have hLed := ordinary_private_card_add_degree_sum hI hLoc.1
  change (∑ x ∈ I, G.degree x) + Q =
    2 * (67 - I.card) + ∑ x ∈ W, (ordinaryContacts G I x - 2) at hLed
  have hEx := single_le_sum (s := W) (f := fun x => ordinaryContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  omega

#print axioms rank_eleven_grade_eight_no_low_eight_near_high
end Erdos151.Order67
