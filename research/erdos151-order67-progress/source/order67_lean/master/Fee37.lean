import order67_lean.master.PriceRoot33
import order67_lean.master.SpendBounds34

/-! In the absence of crossings the marked size determines the contribution
of the active vertices to the lower bound for the width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
variable {G : Host}

theorem fee_floor37 (l : Lower) (f : Facts G) (stop : NoSigning G)
    (size : supportSize G = 30)
    (pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v)
    (noCross : crossing G = 0) (hi : exc (J G) ≤ 88) :
    29858 + 7*exc (J G) - loss32 (exc (J G)) (debt G) ≤ 22*Selection.width G := by
  have bill := fee_bound f stop (by omega) (by omega) l.nine l.ten
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have l : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (supportSize G : Int) + Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width supportSize
    rw [← sum_degree,← flat,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    by_cases a : active G v
    · rw [keep,if_pos a]
      have : 0 ≤ fee28 (Reduction.bareDegree G v) := by
        have u := WitnessCore.active_low f.free f.cap a
        have t : (List.range 6).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
      omega
    rw [keep,if_neg a]
    have := pure v a
    omega
  have marked_count := marked_cut_size f.free stop (by rw [noCross]; decide)
  omega

end Erdos151.Order67.Master
