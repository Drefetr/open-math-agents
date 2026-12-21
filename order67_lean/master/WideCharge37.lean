import order67_lean.master.WideCount37
import order67_lean.master.ExcessDouble37
import order67_lean.master.LinkHigh37

/-! Three simultaneous charges covering all high and low double groups. -/
namespace Erdos151.Order67.Master.PureSide.Wide
open Reduction Exterior41 LowerPrices Conflict37
open scoped Classical
variable {G : Host}

noncomputable def slot (G : Host) (n : Nat) (x : V) : Int :=
  (need n (Reduction.bareDegree G x) (highBare G x) (noContact G x)
    (count (singles G x) - j G x) (j G x) : Int)

theorem charge (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (stop : NoSigning G)
    (deg : ∀ v, active G v → degree G v = 13) (w : Witness G (marked G))
    (n : Nat) (hn : n = 10 ∨ n = 11 ∨ n = 12) :
    Exterior41.total (slot G n) ≤
    Exterior41.total (fun y => keep (¬ high G y) (supply n (highBare G y))) := by
  let part : PureSide.Partition G := ⟨p.pure,p.exactMarks⟩
  have row (x : V) : slot G n x ≤ Exterior41.total (fun y => keep (jobs G n y x) 1) := by
    rw [indicator]
    unfold slot need
    split
    · next h =>
      have pure := p.pure x (fun a => by
        have := WitnessCore.active_low f.free f.cap a
        omega)
      have := excessDouble12 pure h.1 f.cap
      exact Int.ofNat_le.mpr (count_mono fun y a => ⟨h.1,a,by omega⟩)
    omega
  have col (y : V) : Exterior41.total (fun x => keep (jobs G n y x) 1) ≤
      keep (¬ high G y) (supply n (highBare G y)) := by
    rw [indicator,keep]
    split
    · exact Int.ofNat_le.mpr (count_jobs f part done stop deg (link_high f w) y n hn)
    next bad =>
      have none : count (jobs G n y) = 0 := count_empty fun _ h =>
        bad (Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap
          (active_zero f part done h.1 h.2.1)))
      rw [none]
      decide
  have all := Exterior41.total_le row
  rw [transpose] at all
  exact Int.le_trans all (Exterior41.total_le col)

end Erdos151.Order67.Master.PureSide.Wide
