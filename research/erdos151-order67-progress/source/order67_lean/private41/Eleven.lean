import order67_lean.private41.Family
import order67_lean.private41.Charge
import order67_lean.private41.Ramsey

/-! The exceptional eleven-anchor rows. A largest possible private
group forces an injection from the W vertices meeting it once into
its members. This part works for arbitrary anchor and exterior sizes. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41
open scoped Classical

variable {F : Host} {A W : Set67} {D : V → Set67}

/-- In a saturated private group any independent set S in W must meet
at least its own size in the group. Otherwise S replaces fewer members
than it adds, violating the one-group independence test. -/
theorem saturatedExchange (f : Family F A W D) {x : V} (a : A x)
    (full : count A + count (D x) = 14) {S R : Set67}
    (sub : ∀ y, S y → W y) (ind : Independent F S)
    (hit : ∀ y u, S y → D x u → F.adj y u → R u) : count S ≤ count R := by
  let T := fun u => D x u ∧ ¬ R u
  let U := fun y => S y ∨ T y
  have free : Independent F U := by
    rintro i j (hi|hi) (hj|hj) e
    · exact ind i j hi hj e
    · exact hj.2 (hit i j hi hj.1 e)
    · exact hi.2 (hit j i hj hi.1 (F.symm e))
    · exact f.ind x a i j hi.1 hj.1 e
  have upper := f.bound (fun i => i = x) (fun _ e => e.symm ▸ a) U
    (fun y h => h.elim (fun s => .inl (sub y s)) (fun t => .inr ⟨x,rfl,t.1⟩)) free
  rw [count_singleton] at upper
  have lower := count_disjoint_le (S := S) (T := T) (U := U)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun y s t => f.dis x y a t.1 (sub y s))
  have cover := count_cover_le (U := D x) (S := R) (T := T)
    (fun y h => (Classical.em (R y)).imp_right (fun no => ⟨h,no⟩))
  omega

theorem saturatedSingles (f : Family F A W D) {x : V} (a : A x)
    (full : count A + count (D x) = 14) :
    count (fun y => W y ∧ into F (D x) y ≤ 1) ≤ count (D x) := by
  let L := (List.finRange 67).filter fun u => decide (D x u)
  have mem (u : V) : u ∈ L ↔ D x u := by simp [L]
  let P := fun u y => W y ∧ into F (D x) y ≤ 1 ∧ F.adj y u
  have cover (y : V) (h : W y ∧ into F (D x) y ≤ 1) : ∃ u ∈ L, P u y := by
    apply Classical.byContradiction
    intro no
    have bound := saturatedExchange f a full (S := fun i => i = y) (R := fun _ => False)
      (fun _ e => e.symm ▸ h.1) (by rintro i j rfl rfl; exact F.loopless _)
      (fun i u eq hu e => no ⟨u,(mem u).mpr hu,h.1,h.2,eq ▸ e⟩)
    rw [count_singleton,count_empty (fun _ h => h)] at bound
    omega
  have unique (u : V) (hu : u ∈ L) : count (P u) ≤ 1 := by
    rw [← count_singleton u]
    apply saturatedExchange f a full (fun _ h => h.1)
      (fun i j hi hj e => f.tf i j u ⟨e,hj.2.2,F.symm hi.2.2⟩)
    intro y v hy hv e
    exact one (A := fun i => D x i ∧ F.adj y i) hy.2.1 ⟨hv,e⟩ ⟨(mem u).mp hu,hy.2.2⟩
  have h := count_covered L P 1 cover unique
  rw [Nat.one_mul] at h
  exact h

/-- Every position outside those single hits costs at least one. -/
theorem saturatedCost (f : Family F A W D) {x : V} (a : A x)
    (full : count A + count (D x) = 14) :
    (count W : Int) - count (D x) ≤ cost F W (D x) := by
  let S := fun y => W y ∧ into F (D x) y ≤ 1
  have le : count S ≤ count (D x) := saturatedSingles f a full
  have h : (count W : Int) - count S ≤ cost F W (D x) := by
    unfold cost over
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro y
    by_cases hy : W y <;> simp [S,keep,hy]
    split <;> omega
  omega

theorem elevenCost (f : Family F A W D) (a : count A = 11)
    (large : 4 ≤ count W) (x : V) (hx : A x) :
    (count (D x) : Int) ≤ 2 + cost F W (D x) := by
  have := f.size x hx
  have := cost_nonneg F W (D x)
  by_cases full : count A + count (D x) = 14
  · have := saturatedCost f hx full
    omega
  · omega

/-- At most two other W vertices can miss a fixed member of W. Otherwise,
a nonedge between two of them extends with the fixed member. -/
theorem elevenDegree (f : Family F A W D) (a : count A = 11)
    (y : V) (hy : W y) : count W ≤ into F W y + 3 :=
  (degree2 f.tf (W := W) (fun S sub ind => by have := f.base S sub ind; omega) hy).1

theorem elevenSlack (f : Family F A W D) (a : count A = 11) :
    over W (fun y => 13 - (count A : Int) - (into F W y : Int)) ≤
      (count W : Int) * (5 - (count W : Int)) := by
  rw [← total_keep]
  apply total_le
  intro y
  by_cases h : W y
  · have := elevenDegree f a y h
    simp only [keep,if_pos h]
    omega
  · simp [keep,h]

theorem eleven (f : Family F A W D) (a : count A = 11) :
    (count W = 5 → budget A D ≤ 22) ∧ (count W = 4 → budget A D ≤ 26) := by
  have h (lo : 4 ≤ count W) :=
    Int.le_trans (charged_budget f (elevenCost f a lo))
      (Int.add_le_add_left (elevenSlack f a) _)
  constructor
  · intro z
    have := h (by omega)
    rw [a,z] at this
    exact this
  · intro z
    have := h (by omega)
    rw [a,z] at this
    exact this

end Erdos151.Order67.Private41
