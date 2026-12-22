import order67_lean.floor125.Data

/-! Degree twelve is checked on the raw encoded rows. Smaller links are
covered by signed upper bounds indexed by degree and ordered link size. -/
namespace Erdos151.Order67.Floor125

def twelves (joint : Bool) := if joint then twelve15 else twelve14

def Projected (i : Mode) (d : Nat) (r : Raw) : Prop :=
  ∃ b, (d,linkOf r,b) ∈ limits i ∧ netOf (schedule i) d r ≤ b

theorem check_limits (i : Mode) :
    (limits i).all (fun p => decide (scalar (coeff i) p.1 p.2.1 p.2.2 ≤ -100)) = true := by
  cases i <;> decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 500000

theorem check_twelve (i : Mode) :
    (twelves i.joint).all (fun r => decide (r.length = 12 ∧
      rowScore i (schedule i) 12 r ≤ -100)) = true := by
  cases i <;> decide +kernel

theorem twelve_bound (i : Mode) {r : Raw} (mem : r ∈ twelves i.joint) :
    rowScore i (schedule i) 12 r ≤ -100 :=
  by
    have a := List.all_eq_true.mp (check_twelve i) r mem
    exact (of_decide_eq_true a).2

theorem projected_bound {i : Mode} {d : Nat} {r : Raw} (mem : Projected i d r) :
    rowScore i (schedule i) d r ≤ -100 := by
  obtain ⟨b,hb,le⟩ := mem
  have checks := List.all_eq_true.mp (check_limits i) (d,linkOf r,b) hb
  have h : scalar (coeff i) d (linkOf r) b ≤ -100 :=
    of_decide_eq_true checks
  unfold rowScore scalar
  exact Int.le_trans (Int.add_le_add_left le _) h

end Erdos151.Order67.Floor125
