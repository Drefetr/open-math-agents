import order67_lean.master.Frontier35
import order67_lean.master.SecWidth


/-! Weighted contact prices using the width floor for 37 highs. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
open private sec_local_fee from order67_lean.master.SecWidth
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

variable {G : Host} {r : V → Nat}

theorem width37_paid (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (h : Reduction.highCount G = 37)
    (paid : 87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G))) :
    83358 + 3 * (422 + 8 * debt G - loss32 (exc (J G)) (debt G)) ≤
      63 * Selection.width G := by
  have bound : width3 G r ≤ 3 * Selection.width G := by
    unfold width3 Selection.width
    rw [← total_mul]
    apply total_le
    intro v
    simp only [LowerPrices.width]
    split <;> split <;> omega
  have fee : Exterior41.total (fun v =>
      8*((degree G v:Int) + Reduction.bareDegree G v - 18 - keep (high G v) 3 +
        keep (active G v) (5 - (Reduction.bareDegree G v:Int)))) ≤
      Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    apply total_le
    intro v
    have dc := degree_le k cap v
    have sp := degree_split G v
    have pure : Reduction.bareDegree G v ≤ 8 ∨ degree G v = Reduction.bareDegree G v := by
      by_cases t : Reduction.bareDegree G v ≤ 8
      · exact Or.inl t
      · exact Or.inr (heavy_pure k stop (by omega))
    have lf := sec_local_fee (degree G v) (Reduction.bareDegree G v) dc (by omega) pure
    unfold keep high
    by_cases a : active G v
    · have low := WitnessCore.active_low k cap a
      simp only [if_pos a]
      split at lf <;> split <;> omega
    · simp only [if_neg a]
      split at lf <;> split <;> omega
  have fixed : Exterior41.total (fun _ => (18:Int)) = 67*18 := by
    simpa [keep,count_all] using total_keep (fun _ => True) 18
  change count (high G) = 37 at h
  rw [total_mul,total_add,total_sub,total_sub,fixed,total_keep,h,← debt_eq] at fee
  unfold wScore at paid
  unfold Selection.width at *
  omega

end Erdos151.Order67.Master.Across
