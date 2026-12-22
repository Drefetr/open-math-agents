import order67_lean.master.ThinWidth

/-! In the 34-high case the same weighted comparison gives a uniform
lower bound on width throughout the last four excess levels. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical

open private local_fee from order67_lean.master.ThinWidth
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem thin_loss {e d : Int} (lo : 18 ≤ e) (hi : e ≤ 24) (even : e % 2 = 0)
    (bot : 26 ≤ d) (top : d ≤ 165) :
    loss32 e d ≤ 7*d + 401 ∧ (d = 26 → loss32 e d = 546) := by
  have grid : [18,20,22,24].all (fun i => (List.range 140).all fun j =>
      let x := 26 + (j : Int)
      decide (loss32 i x ≤ 7*x + 401 ∧ (x = 26 → loss32 i x = 546))) = true := by
    decide +kernel
  have mem : e ∈ [18,20,22,24] := by simp; omega
  have cert := List.all_eq_true.mp (List.all_eq_true.mp grid e mem) (d-26).toNat
    (List.mem_range.mpr (by omega))
  dsimp only at cert
  rw [show 26 + ((d - 26).toNat : Int) = d by omega] at cert
  exact of_decide_eq_true cert

variable {G : Host} {r : V → Nat}

theorem thin_width34 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (h : Reduction.highCount G = 34)
    (loss : loss32 (exc (J G)) (debt G) ≤ 7*debt G + 401)
    (paid : 87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G))) :
    1320 ≤ Selection.width G := by
  have bound : width3 G r ≤ 3 * Selection.width G := by
    unfold width3 Selection.width
    rw [← total_mul]
    apply total_le
    intro v
    simp only [LowerPrices.width]
    split <;> split <;> omega
  have fee : Exterior41.total (fun v =>
      7*((degree G v:Int) + Reduction.bareDegree G v - 18 - keep (high G v) 3 +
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
    have lf := local_fee (degree G v) (Reduction.bareDegree G v) dc (by omega) pure
    unfold keep high
    by_cases a : active G v
    · have low := WitnessCore.active_low k cap a
      simp only [if_pos a]
      split at lf <;> split <;> omega
    · simp only [if_neg a]
      split at lf <;> split <;> omega
  have fixed : Exterior41.total (fun _ => (18:Int)) = 67*18 := by
    simpa [keep,count_all] using total_keep (fun _ => True) 18
  change count (high G) = 34 at h
  rw [total_mul,total_add,total_sub,total_sub,fixed,total_keep,h,← debt_eq] at fee
  unfold wScore at paid
  unfold Selection.width at *
  omega

end Erdos151.Order67.Master.Across
