import order67_lean.master.WeightedBase

/-! Choices on one live set. The slack and excess in each estimate belong
to the same vertex, before the deletion takes place. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

private theorem total_slack (k : K4Free G) (P : Set67) :
    Exterior41.total (fun x => keep (live G P x) (slackAt G P x)) =
      liveDebt G P - energy G P := by
  rw [liveDebt,energy_live k,← total_sub]
  apply total_congr
  intro x
  by_cases hx : live G P x <;> simp [keep,hx,slackAt,extra]

theorem debt_energy (k : K4Free G) (cap : Cap G) (P : Set67) :
    energy G P ≤ liveDebt G P := by
  suffices 0 ≤ liveDebt G P - energy G P by omega
  rw [← total_slack k,← total_zero]
  apply Exterior41.total_le
  intro y
  by_cases h : live G P y
  · rw [keep,if_pos h]
    exact (slack_bounds k cap h).2.1
  simp [keep,h]

/-- Minimise twice the slack plus excess, the ordinary deletion cost
in half units. Its sum is twice the debt minus the energy. -/
theorem ordinary_choice (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (inherited G P)) (sz : 27 ≤ count (live G P)) :
    ∃ x, live G P x ∧ 27 * (2 * slackAt G P x + extra G P x) ≤
      2 * liveDebt G P - energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  let cost := fun y => 2 * slackAt G P y + extra G P y
  have nonneg {y} (h : live G P y) : 0 ≤ cost y := by
    obtain ⟨_,_,_⟩ := slack_bounds k cap h
    unfold cost
    omega
  obtain ⟨x,hx,least⟩ := minimise (fun y => (cost y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  have avg : (count (live G P) : Int) * cost x ≤
      2 * liveDebt G P - energy G P := by
    rw [← total_keep,liveDebt,energy_live k,← total_mul,← total_sub]
    apply Exterior41.total_le
    intro y
    by_cases hy : live G P y
    · simp only [keep,if_pos hy]
      have cmp : cost x ≤ cost y := by
        have := least y hy
        have := nonneg hy
        omega
      refine Int.le_trans cmp ?_
      unfold cost slackAt extra
      omega
    simp [keep,hy]
  exact ⟨x,hx,Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show (27 : Int) ≤ (count (live G P) : Int) by omega) (nonneg hx)) avg⟩

/-- For a positive aggregate shifted excess, some vertex with positive
shifted excess has at most the aggregate ratio of slack to shifted excess.
Vertices below the threshold contribute with their signed excess. -/
theorem ratio_choice (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (inherited G P))
    (r : Int) (pos : 0 < energy G P - (count (live G P) : Int) * r) :
    ∃ x, live G P x ∧ r < extra G P x ∧
      (energy G P - (count (live G P) : Int) * r) * slackAt G P x ≤
      (liveDebt G P - energy G P) * (extra G P x - r) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  obtain ⟨z,hz,high⟩ := minimise (fun y => (5 - extra G P y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  have above : r < extra G P z := by
    apply Int.lt_of_not_ge
    intro le
    have bound : energy G P ≤ (count (live G P) : Int) * r := by
      rw [energy_live k,← total_keep]
      apply Exterior41.total_le
      intro y
      by_cases h : live G P y
      · simp only [keep,if_pos h]
        change extra G P y ≤ r
        have := high y h
        obtain ⟨_,_,_⟩ := slack_bounds k cap h
        omega
      simp [keep,h]
    omega
  let A := energy G P - (count (live G P) : Int) * r
  let B := liveDebt G P - energy G P
  have nn : 0 ≤ B := Int.sub_nonneg_of_le (debt_energy k cap P)
  let q := fun y => keep (live G P y) (extra G P y - r)
  let l := fun y => keep (live G P y) (slackAt G P y)
  have eq : Exterior41.total q = A := by
    unfold A
    rw [energy_live k,← total_keep,← total_sub]
    apply total_congr
    intro y
    by_cases h : live G P y <;> simp [q,keep,h,extra]
  have el : Exterior41.total l = B := total_slack k P
  apply Classical.byContradiction
  intro no
  have strict : Exterior41.total (fun y => B * q y + keep (y = z) 1) ≤
      Exterior41.total (fun y => A * l y) := by
    apply Exterior41.total_le
    intro y
    by_cases h : live G P y
    · simp only [q,l,keep,if_pos h]
      by_cases over : r < extra G P y
      · have fail : ¬ A * slackAt G P y ≤ B * (extra G P y - r) :=
          fun t => no ⟨y,h,over,t⟩
        split <;> omega
      have ne : y ≠ z := fun e => over (e.symm ▸ above)
      have upper := Int.mul_le_mul_of_nonneg_left (show extra G P y - r ≤ 0 by omega) nn
      have lower := Int.mul_nonneg (show 0 ≤ A from Int.le_of_lt pos) (slack_bounds k cap h).2.1
      rw [if_neg ne,Int.add_zero]
      rw [Int.mul_zero] at upper
      exact Int.le_trans upper lower
    have ne : y ≠ z := fun e => h (e.symm ▸ hz)
    simp [q,l,keep,ne,h]
  rw [total_add,total_mul,indicator,count_singleton,total_mul,eq,el,Int.mul_comm B] at strict
  omega

end Erdos151.Order67.Master
