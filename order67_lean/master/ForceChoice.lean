import order67_lean.master.ForceSum

/-! Choose a live deletion by averaging the signed action costs. The
population ranges from 27 to 37, so either endpoint may be needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

private theorem force_slack (k : K4Free G) (P : Set67) :
    Exterior41.total (fun x => keep (live G P x) (slackAt G P x)) =
      liveDebt G P - energy G P := by
  rw [liveDebt,energy_live k,← total_sub]
  apply total_congr
  intro x
  by_cases hx : live G P x <;> simp [keep,hx,slackAt,extra]

theorem force_choice (k : K4Free G) (nine : NineRemoval G)
    (sz : 27 ≤ count (live G P)) (top : count (live G P) ≤ 37)
    {p : Move} {d : Int} (h : 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) (hi : liveDebt G P ≤ d) :
    ∃ x, live G P x ∧ below p (energy G P) d (extra G P x) (slackAt G P x) (forced G P x) := by
  apply Classical.byContradiction
  intro none
  let z := p.1 * energy G P + p.2.1 * (d - energy G P)
  let K := max (z / 27) (z / 37) + 1
  have each (x : V) (hx : live G P x) :
      K ≤ actionCost p (extra G P x) (slackAt G P x) (forced G P x) := by
    have no : ¬ below p (energy G P) d (extra G P x) (slackAt G P x) (forced G P x) :=
      fun b => none ⟨x,hx,b⟩
    unfold below at no
    unfold K z
    omega
  have avg : (count (live G P) : Int) * K ≤
      p.1 * energy G P + p.2.1 * (liveDebt G P - energy G P) +
      p.2.2 * (Exterior41.total (fun x => keep (live G P x) (designated (extra G P x))) -
        Exterior41.total (fun x => keep (live G P x) (forced G P x))) := by
    rw [← total_keep,← force_slack k,energy_live k,← total_sub,← total_mul,
      ← total_mul,← total_mul,← total_add,← total_add]
    apply Exterior41.total_le
    intro x
    by_cases hx : live G P x
    · simp only [keep,if_pos hx]
      exact each x hx
    simp [keep,hx]
  have le : (count (live G P) : Int) * K ≤ z := by
    have slack := Int.mul_le_mul_of_nonneg_left
      (show liveDebt G P - energy G P ≤ d - energy G P by omega) h.1
    have forced_le := Int.mul_le_mul_of_nonneg_left (forced_sum k nine P) h.2
    rw [Int.mul_sub p.2.2] at avg
    unfold z
    omega
  have lower : z < 27 * K ∧ z < 37 * K := by unfold K; omega
  by_cases pos : 0 ≤ K
  · have := Int.mul_le_mul_of_nonneg_right (show 27 ≤ (count (live G P) : Int) by omega) pos
    omega
  have := Int.mul_le_mul_of_nonneg_right (show (count (live G P) : Int) ≤ 37 by omega)
    (by omega : 0 ≤ -K)
  rw [Int.mul_neg,Int.mul_neg] at this
  omega

end Erdos151.Order67.Master

