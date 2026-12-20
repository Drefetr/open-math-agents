import order67_lean.master.Payment

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion
open WitnessCore (live)

noncomputable def liveDebt (G : Host) (P : Set67) : Int :=
  Exterior41.total fun v => keep (live G P v) (5 - (into (Trim.bare G) P v : Int))

theorem debt_root (G : Host) : liveDebt G (fun _ => True) = debt G := by
  rw [liveDebt, WitnessCore.live_all, debt_eq]
  apply total_congr
  intro v
  simp [into, Trim.bare, bareDegree]

/-- Deleting a live vertex removes its own deficit. Each surviving live
bare neighbour can gain one, and any further loss of live vertices only
decreases the debt. -/
theorem debt_step {G : Host} {P : Set67} {x : V}
    (k : K4Free G) (cap : Cap G) (hx : live G P x) :
    liveDebt G (erase P x) ≤ liveDebt G P + 5 - 2 * (5 - (into (Trim.bare G) P x : Int)) := by
  let B := Trim.bare G
  have step : Exterior41.total (fun v =>
      keep (live G (erase P x) v) (5 - (into B (erase P x) v : Int)) +
      keep (v = x) (5 - (into B P x : Int))) ≤
      Exterior41.total (fun v => keep (live G P v) (5 - (into B P v : Int)) +
        keep (P v ∧ B.adj x v) 1) := by
    apply Exterior41.total_le
    intro v
    by_cases e : v = x
    · subst v
      have off : ¬ live G (erase P x) x := fun h => (WitnessCore.live_subset h).2 rfl
      simp [keep,off,hx,B.loopless]
    by_cases h : live G (erase P x) v
    · have old : live G P v := WitnessCore.live_mono (fun _ t => t.1) h
      have pv : P v := WitnessCore.live_subset old
      by_cases edge : B.adj x v
      · have le : into B P v ≤ into B (erase P x) v + count (fun y => y = x) := by
          apply count_cover_le
          intro y hy
          by_cases eq : y = x
          · exact .inr eq
          · exact .inl ⟨⟨hy.1,eq⟩,hy.2⟩
        rw [count_singleton] at le
        simp only [keep,if_pos h,if_neg e,if_pos old,if_pos (And.intro pv edge)]
        omega
      · have le : into B P v ≤ into B (erase P x) v := by
          apply count_mono
          intro y hy
          exact ⟨⟨hy.1, fun eq => edge (eq ▸ B.symm hy.2)⟩,hy.2⟩
        simp [keep,h,e,old,edge]
        omega
    · have lo : 0 ≤ keep (live G P v) (5 - (into B P v : Int)) := by
        by_cases old : live G P v
        · have act : live G (fun _ => True) v := WitnessCore.live_mono (fun _ _ => trivial) old
          rw [WitnessCore.live_all] at act
          have deg := WitnessCore.active_low k cap act
          have le : into B P v ≤ bareDegree G v := count_mono fun _ t => t.2
          rw [keep,if_pos old]
          omega
        simp [keep,old]
      rw [keep,if_neg h,keep,if_neg e]
      have pos : 0 ≤ keep (P v ∧ B.adj x v) 1 := by unfold keep; split <;> omega
      omega
  rw [total_add,total_add,total_keep,count_singleton,indicator] at step
  change liveDebt G (erase P x) + (1 : Int) * (5 - (into B P x : Int)) ≤
    liveDebt G P + (into B P x : Int) at step
  unfold B at step
  omega

end Erdos151.Order67.Master
