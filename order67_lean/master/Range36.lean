import order67_lean.master.Floor28Strong
import order67_lean.master.Crossing36
import order67_lean.master.Wide36Exclude
import order67_lean.master.BusyRange36

/-! The lower bound on the individual excess transfers to the whole active
support by the critical cut inequality. At 36 highs the positive cuts then
give a contradiction, leaving only the full support with a pure exterior. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G Q : Host}

theorem individual22 (a : Local) (f : Facts G) (w : Witness G Q)
    (lo : 28 ≤ order Q) (hi : order Q ≤ 31) : 22 ≤ exc Q := by
  by_cases n : order Q = 28
  · exact floor28_strong a f w n
  by_cases m : order Q = 29
  · have even := LowerDensity.even_exc Q
    by_cases s : exc Q ≤ 18
    · have := f.rank Q w (by omega) hi s
      omega
    by_cases e : exc Q = 20
    · exact (exclude20at29 a f w m e).elim
    omega
  exact order30_floor a f w (by omega) hi

theorem support22 (a : Local) (f : Facts G) (fl : WitnessCore.OrderFloor G 28)
    (hi : supportSize G ≤ 31) : 22 ≤ exc (J G) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have := f.span (by omega) Q w
  exact Int.not_lt_of_ge (Int.le_trans
    (individual22 a f w (fl Q w) (by omega)) (exc_le f.free w)) small

theorem range36 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 36) :
    crossing G = 0 ∧ supportSize G = 31 ∧ 22 ≤ exc (J G) ∧ Spend36.SmallCase G := by
  have := f.top
  have lo := support22 a f fl (by omega)
  obtain ⟨db,hi,cap,_⟩ := tight36 a l f stop done h fl
  by_cases many : 8 ≤ crossing G
  · exact (exclude_many36 a l f stop done h fl (cap many) db many lo).elim
  obtain ⟨c,sz⟩ := crossing36 a l f stop done h fl (by omega)
  exact ⟨c,sz,lo,Spend36.pure_small36 l f stop done h fl c hi⟩

end Erdos151.Order67.Master
