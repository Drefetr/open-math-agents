import order67_lean.master.Debt
import order67_lean.master.Drop

/-! At a live vertex, separate the debt into excess marked degree
and slack. Choose a single vertex whose slack is at most the mean. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

noncomputable def extra (G : Host) (P : Set67) (x : V) : Int :=
  (into (marked G) (live G P) x : Int) - 8

noncomputable def slackAt (G : Host) (P : Set67) (x : V) : Int :=
  5 - (into (Trim.bare G) P x : Int) - extra G P x

theorem slack_bounds (k : K4Free G) (cap : Cap G) {x : V} (h : live G P x) :
    0 ≤ extra G P x ∧ 0 ≤ slackAt G P x ∧ slackAt G P x + extra G P x ≤ 5 := by
  have lo : 8 ≤ into (marked G) (live G P) x :=
    Nat.le_trans (WitnessCore.live_degree k h) (count_mono fun _ e => ⟨e.2.2,e.1⟩)
  have mb : into (marked G) (live G P) x ≤ degree (marked G) x :=
    count_mono fun _ e => e.2
  have bb : into (Trim.bare G) P x ≤ bareDegree G x := count_mono fun _ e => e.2
  have := degree_split G x
  have := degree_le k cap x
  unfold slackAt extra
  omega

theorem choose_live (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (inherited G P)) :
    ∃ x, live G P x ∧ 0 ≤ extra G P x ∧ 0 ≤ slackAt G P x ∧
      slackAt G P x + extra G P x ≤ 5 ∧
      (count (live G P) : Int) * slackAt G P x ≤ liveDebt G P - energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  obtain ⟨x,hx,least⟩ := minimise (fun y => (slackAt G P y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  obtain ⟨e,b,c⟩ := slack_bounds k cap hx
  refine ⟨x,hx,e,b,c,?_⟩
  rw [← total_keep,liveDebt,energy_live k,← total_sub]
  apply Exterior41.total_le
  intro y
  by_cases h : live G P y
  · have := least y h
    have := (slack_bounds k cap h).2.1
    simp only [keep,if_pos h]
    change slackAt G P x ≤ slackAt G P y
    omega
  simp [keep,h]

end Erdos151.Order67.Master
