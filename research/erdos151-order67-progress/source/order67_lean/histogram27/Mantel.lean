import order67_lean.exterior41.Exterior41

/-! The internal degree test on an arbitrary union of weight classes. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

private theorem product_bound (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have sq : 0 ≤ (a - b) * (a - b) := by
    rcases Int.le_total 0 (a - b) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm b a] at sq
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a]
  omega

/-- Split P at a largest neighbourhood in P. Each vertex in the
neighbourhood sees only the other side, and each vertex on that side
has degree into P bounded by the neighbourhood size. -/
theorem mantel {F : Host} (tf : ∀ i j k, ¬ Tri F i j k) (P : Set67) :
    2 * mass F P P ≤ (count P : Int) * count P := by
  obtain ⟨v,_,best⟩ := minimise (fun x => count P - into F P x) (fun _ => True) 0 trivial
  let A := fun x => P x ∧ F.adj v x
  let B := fun x => P x ∧ ¬ F.adj v x
  have size : (count P : Int) = count A + (count B : Int) := by
    have dis := count_disjoint_le (S := A) (T := B) (U := P)
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h k => k.2 h.2)
    have cov := count_cover_le (S := A) (T := B) (U := P) (by
      intro x hx
      by_cases e : F.adj v x
      · exact .inl ⟨hx,e⟩
      · exact .inr ⟨hx,e⟩)
    omega
  have deg (x : V) : into F P x ≤ count A := by
    have := best x trivial
    have upper : into F P x ≤ count P := count_mono fun _ h => h.1
    change into F P x ≤ into F P v
    omega
  have bound : mass F P P ≤ (count A : Int) * count B + (count B : Int) * count A := by
    unfold mass
    rw [← total_keep,← total_keep,← total_add]
    apply total_le
    intro x
    by_cases hx : P x
    · by_cases vx : F.adj v x
      · have small : into F P x ≤ count B := count_mono fun y h =>
          ⟨h.1,fun vy => tf v x y ⟨vx,h.2,F.symm vy⟩⟩
        simpa [keep,A,B,hx,vx] using small
      · simpa [keep,A,B,hx,vx] using deg x
    · simp [keep,A,B,hx]
  rw [Int.mul_comm (count B : Int) (count A : Int)] at bound
  rw [size]
  have := product_bound (count A) (count B)
  omega

end Erdos151.Order67.Weighted27
