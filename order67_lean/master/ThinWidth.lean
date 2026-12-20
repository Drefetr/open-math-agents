import order67_lean.master.Last33

/-! Width in the last non-pure windows follows from the weighted comparison,
the debit on active vertices and purity above bare degree eight. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical

private theorem local_fee (d b : Nat) (cap : d ≤ 13) (sub : b ≤ d)
    (pure : b ≤ 8 ∨ d = b) :
    (if 6 ≤ b then 7*((d:Int)+b-21) else 0) ≤ fee28 b := by
  have test : (List.range 14).all (fun d => (List.range (d+1)).all (fun b =>
      decide ((b ≤ 8 ∨ d=b) → (if 6 ≤ b then 7*((d:Int)+b-21) else 0) ≤ fee28 b))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  exact test d (by omega) b (by omega) pure

private theorem window_loss (t : Nat) (e d : Int) (thin : remaining33 t e (d-e)) :
    loss32 e d - 7*d ≤ 408 := by
  unfold remaining33 at thin
  have cases : (e=18 ∨ e=20) ∧ (d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30) := by omega
  rcases cases with ⟨(rfl|rfl), rfl|rfl|rfl|rfl|rfl⟩ <;> first | omega | decide +kernel

variable {G : Host} {r : V → Nat}

theorem thin_width (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (h : Reduction.highCount G = 33)
    (thin : remaining33 (supportSize G) (exc (J G)) (debt G - exc (J G)))
    (paid : 87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G))) :
    1328 ≤ Selection.width G := by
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
  change count (high G) = 33 at h
  rw [total_mul,total_add,total_sub,total_sub,fixed,total_keep,h,← debt_eq] at fee
  have loss := window_loss _ _ _ thin
  unfold wScore at paid
  unfold Selection.width at *
  omega

end Erdos151.Order67.Master.Across
