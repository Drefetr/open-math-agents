import order67_lean.master.WeightedBase
import order67_lean.master.FeeStep

/-! Below excess 26 every live deletion terminates. Choose a vertex by
averaging the exact terminal cost for the comparison being used. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

private theorem last_choice (k : K4Free G) (cap : Cap G) (small : supportSize G ≤ 43)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) (low : energy G P < 26)
    (a b : Int) (pos : 0 ≤ b) (le : b ≤ a) :
    ∃ x, live G P x ∧ Colourable (inherited G (erase P x)) ∧
      a * slackAt G P x + b * extra G P x ≤ (a * liveDebt G P - (a-b) * 18) / 27 := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have sz : 27 ≤ count (live G P) :=
    Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))
  have energyLo := Int.le_trans (ex Q w) (energy_contains k w s)
  let cost := fun y => a * slackAt G P y + b * extra G P y
  have nonneg {y} (h : live G P y) : 0 ≤ cost y := by
    obtain ⟨q,l,_⟩ := slack_bounds k cap h
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_trans pos le) l) (Int.mul_nonneg pos q)
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  obtain ⟨x,hx,least⟩ := minimise (fun y => (cost y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  refine ⟨x,hx,?_,?_⟩
  · apply Classical.byContradiction
    intro still
    obtain ⟨R,u,t⟩ := WitnessCore.noncolourable_inherited_iff.mp still
    have := Int.le_trans (ex R u) (energy_contains k u t)
    have := energy_pay k fl small hx still
    have q := (slack_bounds k cap hx).1
    unfold extra at q
    omega
  have avg : (count (live G P) : Int) * cost x ≤
      a * liveDebt G P - (a-b) * energy G P := by
    rw [← total_keep,liveDebt,energy_live k,← total_mul,← total_mul,← total_sub]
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
      rw [Int.mul_sub a _ (_ - 8),Int.sub_mul]
      omega
    simp [keep,hy]
  have := Int.mul_le_mul_of_nonneg_right
    (show (27 : Int) ≤ (count (live G P) : Int) by omega) (nonneg hx)
  have := Int.mul_le_mul_of_nonneg_left energyLo (show 0 ≤ a-b by omega)
  change cost x ≤ _
  omega

theorem weighted_last (k : K4Free G) (cap : Cap G) (small : supportSize G ≤ 43)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) (low : energy G P < 26) :
    ∃ x, live G P x ∧ Colourable (inherited G (erase P x)) ∧
      102 * slackAt G P x + 44 * extra G P x ≤ (792 + 102 * (liveDebt G P - 18)) / 27 := by
  obtain ⟨x,hx,c,avg⟩ := last_choice k cap small fl ex bad low 102 44 (by decide) (by decide)
  exact ⟨x,hx,c,by omega⟩

end Erdos151.Order67.Master
