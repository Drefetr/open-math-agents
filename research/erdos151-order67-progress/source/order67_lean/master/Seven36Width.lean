import order67_lean.master.Seven36Geometry

/-! Use the actual marked volume and the unique exposed high to
obtain the starting width from the weighted payment. -/
namespace Erdos151.Order67.Master.Seven36
open Reduction Exterior41 Lower33 LowerPrices
open private qfee from order67_lean.master.PriceRoot33
open private grid_mono from order67_lean.master.Force32Walk
variable {G : Host}

theorem lower (f : Facts G) (stop : NoSigning G) (l : Lower) (size : supportSize G ≤ 31)
    (five : 5 ≤ crossing G) (few : crossing G ≤ 7) (dh : debt G ≤ 57)
    {E L : Int} (le : exc (J G) ≤ E) (hi : E ≤ 52) (ev : E % 2 = 0)
    (loss : loss32 E 57 ≤ L) :
    29454 + 12*(supportSize G:Int) + 7 * exc (J G) + 14 * crossing G ≤ 22 * Selection.width G + L := by
  have lo := f.bottom
  have bound := internal_le_debt f.free f.cap
  have top := grid_mono (d := debt G) (E := E) (D := 57) lo (by omega) f.even ev
    (by omega) (by decide) le dh
  have bill := fee_bound f stop (by omega) (by omega) l.nine l.ten
  obtain ⟨cnt,_⟩ := exterior_mass f.free stop few
  have one : count (exposed G) = 1 := by
    have := (exterior_mass f.free stop few).2
    omega
  have flat : Exterior41.total (fun _ => 138) = 9246 := by decide +kernel
  have price : 7 * Selection.width G + 7 * twice (marked G) ≤
      9246 + 44 * (supportSize G : Int) + 44 * (count (exposed G) : Int) +
        Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    unfold Selection.width supportSize
    rw [← sum_degree,← flat,← indicator,← indicator]
    simp only [← total_mul,← total_add]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have := qfee (Reduction.bareDegree G v) (by omega)
    have nn : 0 ≤ fee28 (Reduction.bareDegree G v) := by
      have t : (List.range 14).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
    by_cases a : active G v
    · rw [keep,if_pos a]
      unfold keep
      split <;> omega
    by_cases b : exposed G v
    · simp only [keep,if_neg a,if_pos b]
      omega
    have z : degree (marked G) v = 0 := by
      have non : ¬ support (marked G) v := fun s => b ⟨a,s⟩
      have := mt WitnessCore.support_iff_degree_pos.mpr non
      omega
    simp only [keep,if_neg a,if_neg b]
    omega
  have marked_count := marked_cut_size f.free stop few
  omega

end Erdos151.Order67.Master.Seven36
