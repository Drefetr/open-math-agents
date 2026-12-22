import order67_lean.master.Width34

/-! Five crossing marks force exactly one mixed exterior vertex.
The result does not depend on a bound for active debt. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem marked_exterior (k : K4Free G) (stop : NoSigning G) (few : crossing G ≤ 7) :
    Exterior41.total (fun v => keep (¬ active G v) (degree (marked G) v : Int)) = crossing G := by
  rw [crossing_eq,mass_symm]
  apply total_congr
  intro v
  by_cases h : active G v
  · simp [keep,h,complement]
  have z := seven_degree k stop few v h
  unfold Selection.a at z
  have := degree_split G v
  simp only [complement,keep,h,not_false_eq_true,if_true]
  omega

theorem mixed34 (k : K4Free G) (stop : NoSigning G) (eq : crossing G = 5) :
    ∃ x, ¬ active G x ∧ degree (marked G) x = 5 ∧
      ∀ v, ¬ active G v → v ≠ x → degree G v = Reduction.bareDegree G v := by
  let f := fun v => keep (¬ active G v) (degree (marked G) v : Int)
  have total : Exterior41.total f = 5 := (marked_exterior k stop (by omega)).trans eq
  have pos (v) : 0 ≤ f v := by unfold f keep; split <;> omega
  have ex : ∃ x, 0 < f x := by
    apply Classical.byContradiction
    intro none
    have le : Exterior41.total f ≤ Exterior41.total (fun _ => 0) :=
      Exterior41.total_le (fun v => Int.le_of_not_gt (fun h => none ⟨v,h⟩))
    rw [total_zero] at le
    omega
  obtain ⟨x,hx⟩ := ex
  have off : ¬ active G x := by intro h; simp [f,keep,h] at hx
  simp [f,keep,off] at hx
  have large : 5 ≤ degree (marked G) x := by
    apply Classical.byContradiction
    intro h
    have := heavy_pure k stop (show degree (marked G) x ≤ 4 by omega)
    have := degree_split G x
    omega
  let fee := fun v => f v - keep (v = x) 5
  have nonneg (v) : 0 ≤ fee v := by
    by_cases h : v = x
    · subst v
      simp [fee,f,keep,off]
      omega
    simpa [fee,keep,h] using pos v
  have zero : Exterior41.total fee = 0 := by
    unfold fee
    rw [total_sub,total,total_keep,count_singleton]
    decide
  have z := Weighted27.Ramsey.pointwise_zero nonneg zero
  refine ⟨x,off,?_,?_⟩
  · have u := z x
    simp [fee,f,keep,off] at u
    omega
  · intro v hv ne
    have u := z v
    simp [fee,f,keep,hv,ne] at u
    have := degree_split G v
    omega

end Erdos151.Order67.Master
