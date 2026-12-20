import order67_lean.master.WeightedBase

/-! Residual bare degrees retain their original edge labels. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LiveDeletion
open WitnessCore (live)

theorem fees_root (G : Host) :
    fees G (fun _ => True) = Exterior41.total (fun v => fee28 (bareDegree G v)) := by
  apply total_congr
  intro v
  simp [keep,into,Trim.bare,bareDegree]

private theorem fee_jump {i : Nat} (hi : i < 13) : fee28 (i+1) - fee28 i ≤ 14 := by
  have check : (List.range 13).all (fun j =>
      decide (fee28 (j+1) - fee28 j ≤ 14)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

/-- A live vertex pays no fee. Each of its remaining bare neighbours
loses a single degree. Use the same calculation for both fee schedules. -/
theorem fee_change {G : Host} {P : Set67} {x : V}
    (k : K4Free G) (cap : Cap G) (hx : live G P x) (f : Nat → Int) (rate : Int)
    (vanishes : ∀ {i}, i ≤ 5 → f i = 0) (jump : ∀ {i}, i < 13 → f (i+1) - f i ≤ rate) :
    Exterior41.total (fun v => keep (P v) (f (into (Trim.bare G) P v))) -
    Exterior41.total (fun v => keep (erase P x v) (f (into (Trim.bare G) (erase P x) v))) ≤
      rate * (into (Trim.bare G) P x : Int) := by
  let B := Trim.bare G
  have px := WitnessCore.live_subset hx
  have step : Exterior41.total (fun v =>
      keep (P v) (f (into B P v)) -
      keep (erase P x v) (f (into B (erase P x) v))) ≤
      Exterior41.total (fun v => keep (P v ∧ B.adj x v) rate) := by
    apply Exterior41.total_le
    intro v
    by_cases pv : P v
    · by_cases e : v = x
      · subst v
        have act : live G (fun _ => True) x := WitnessCore.live_mono (fun _ _ => trivial) hx
        rw [WitnessCore.live_all] at act
        have lo : into B P x ≤ 5 := Nat.le_trans
          (count_mono (fun _ t => t.2)) (WitnessCore.active_low k cap act)
        have z : f (into B P x) = 0 := vanishes lo
        simp [keep,erase,z,B.loopless]
      have ok : erase P x v := ⟨pv,e⟩
      simp only [keep,if_pos pv,if_pos ok]
      by_cases edge : B.adj x v
      · have lt : into B (erase P x) v < into B P v :=
          count_lt (fun _ h => ⟨h.1.1,h.2⟩) (v := x) ⟨px,B.symm edge⟩ (fun h => h.1.2 rfl)
        have le : into B P v ≤ into B (erase P x) v + count (fun y => y = x) := by
          apply count_cover_le
          intro y hy
          by_cases eq : y = x
          · exact .inr eq
          · exact .inl ⟨⟨hy.1,eq⟩,hy.2⟩
        rw [count_singleton] at le
        have d : into B P v ≤ 13 :=
          Nat.le_trans (count_mono (fun _ t => t.2.1)) (degree_le k cap v)
        rw [if_pos (And.intro pv edge),show into B P v = into B (erase P x) v + 1 by omega]
        exact jump (by omega)
      · have same : into B P v = into B (erase P x) v := by
          apply Nat.le_antisymm _ (count_mono fun _ t => ⟨t.1.1,t.2⟩)
          exact count_mono fun _ t => ⟨⟨t.1,fun eq => edge (eq ▸ B.symm t.2)⟩,t.2⟩
        simp [edge,same]
    · simp [keep,erase,pv]
  rw [total_sub,total_keep,Int.mul_comm] at step
  exact step

theorem fee_step {G : Host} {P : Set67} {x : V}
    (k : K4Free G) (cap : Cap G) (hx : live G P x) :
    fees G P - fees G (erase P x) ≤ 14 * (into (Trim.bare G) P x : Int) := by
  apply fee_change k cap hx fee28 14 _ fee_jump
  intro i hi
  unfold fee28 ComparisonFloors.theta
  split <;> omega

end Erdos151.Order67.Master
