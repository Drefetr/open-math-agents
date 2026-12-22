import order67_lean.lowerdensity.Feed

/-! Below degree ten, remove paid incidences from every chosen cycle.
The remaining incidences use each undirected edge at most once. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33

variable {Q : Host}

theorem ring_count (a : Arrows Q) (k : K4Free Q) (m : Minimal Q)
    (hi : ∀ x, support Q x → degree Q x ≤ 9)
    (both : ∀ (x y : V) (S T : Set67), Ring a x S → Ring a y T →
      S y → T x → Paid a x S y ∨ Paid a y T x) :
    2 * (order Q : Int) ≤ 3 * exc Q := by
  have sets (x : V) : ∃ S, support Q x → Ring a x S := by
    by_cases h : support Q x
    · obtain ⟨S,r⟩ := ring a k x h
      exact ⟨S,fun _ => r⟩
    exact ⟨fun _ => False,fun s => (h s).elim⟩
  let S (x : V) := (sets x).choose
  have valid (x) (h : support Q x) : Ring a x (S x) := (sets x).choose_spec h
  let R := fun x y => support Q x ∧ S x y ∧ ¬ Paid a x (S x) y
  let cost := fun x y => keep (R x y) 1
  have lower : total (fun x => 5 * keep (support Q x) 1 - weight Q x) ≤
      total (fun x => total (cost x)) := by
    apply total_le
    intro x
    unfold cost
    rw [indicator]
    by_cases h : support Q x
    · have cov : count (S x) ≤ count (R x) + count (Paid a x (S x)) := by
        apply count_cover_le
        intro y hy
        by_cases p : Paid a x (S x) y
        · exact .inr p
        exact .inl ⟨h,hy,p⟩
      have := paid_le (valid x h) (hi x h)
      have := (valid x h).size
      have := WitnessCore.minimum_degree k m h
      simp only [weight,keep,if_pos h]
      omega
    · simp [weight,keep,h,isolated h]
  have edge {x y} (h : R x y) : Q.adj x y := (valid x h.1).sub _ h.2.1
  have upper : total (fun x => total (cost x)) + total (fun y => total fun x => cost x y) ≤
      total (fun x => (degree Q x : Int)) := by
    rw [← total_add]
    apply total_le
    intro x
    unfold degree
    rw [← indicator,← total_add]
    apply total_le
    intro y
    by_cases h : R x y
    · have no : ¬ R y x := fun g =>
        (both x y _ _ (valid x h.1) (valid y g.1) h.2.1 g.2.1).elim h.2.2 g.2.2
      simp [cost,keep,h,no,edge h]
    · by_cases g : R y x
      · simp [cost,keep,h,g,Q.symm (edge g)]
      simp only [cost,keep,if_neg h,if_neg g]
      split <;> omega
  rw [← transpose cost,sum_degree] at upper
  rw [total_sub,total_mul,indicator,sum_weight] at lower
  unfold exc
  unfold order at *
  omega

end Erdos151.Order67.LowerDensity
