import order67_lean.master.Low36Geometry

/-! Use the actual marked volume and the unique inactive low to
obtain the starting width from the weighted payment. -/
namespace Erdos151.Order67.Master.Low36
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
open private grid_mono from order67_lean.master.Force32Walk
variable {G : Host}

theorem low_width (f : Facts G) (stop : NoSigning G) (l : Lower)
    (h : Reduction.highCount G = 36) (size : supportSize G = 30)
    (pure : Small35.Pure G) (dh : debt G ≤ 57)
    (five : 5 ≤ crossing G) (loE : 28 ≤ exc (J G)) (hiE : exc (J G) ≤ 32) :
    1320 ≤ Selection.width G := by
  have lo := f.bottom
  have bound := internal_le_debt f.free f.cap
  have top := grid_mono (d := debt G) (E := 32) (D := 57) lo (by omega) f.even
    (by decide) (by omega) (by decide) hiE dh
  have loss : loss32 32 57 ≤ 940 := by decide +kernel
  have bill := fee_bound f stop (by omega) (by omega) l.nine l.ten
  have k := f.free
  have cap := f.cap
  have active_total : Exterior41.total (fun x => keep (active G x) (degree (marked G) x : Int)) =
      8*(supportSize G : Int) + full G := by
    unfold full supportSize
    rw [← indicator,← total_mul,← total_add]
    apply total_congr
    intro x
    unfold keep
    split <;> omega
  have beyond : crossing G ≤ Exterior41.total
      (fun x => keep (Selection.inactive G x) (degree (marked G) x : Int)) := by
    rw [crossing_eq,mass_symm]
    apply Exterior41.total_le
    intro x
    have le : into (marked G) (active G) x ≤ degree (marked G) x := count_mono fun _ e => e.2
    by_cases y : high G x
    · have := pure x y
      have := degree_split G x
      unfold keep
      split <;> split <;> omega
    by_cases act : active G x <;> simp [complement,Selection.inactive,keep,act,y,le]
  have id := crossing_identity k
  have allMarks : 8*(supportSize G : Int) + full G + crossing G ≤ twice (marked G) := by
    rw [← active_total,← sum_degree]
    refine Int.le_trans (Int.add_le_add_left beyond _) ?_
    rw [← total_add]
    apply Exterior41.total_le
    intro v
    by_cases act : active G v <;> by_cases y : high G v <;> simp [Selection.inactive,keep,act,y]
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have price : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (count (Small35.lows G) : Int) +
        Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width
    rw [← sum_degree,← flat,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    have nn : 0 ≤ fee28 (Reduction.bareDegree G v) := by
      have t : (List.range 14).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
    by_cases a : high G v
    · have := pure v a
      simp only [Small35.lows,keep,a,not_true_eq_false,if_false]
      omega
    simp only [Small35.lows,keep,a,not_false_eq_true,if_true]
    omega
  rw [Low36.size h] at price
  omega

end Erdos151.Order67.Master.Low36
