import order67_lean.private41.Family

/-! Counting neighbours in the private groups. A group met by a
neighbourhood spends one anchor, then each further hit uses one unit
of the same neighbourhood's remaining independence bound. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

noncomputable def cost (F : Host) (W U : Set67) : Int :=
  over W fun y => max 0 ((into F U y : Int) - 1)

theorem cost_nonneg (F : Host) (W U : Set67) : 0 ≤ cost F W U := by
  have h : Exterior41.total (fun _ => 0) ≤ cost F W U := by
    unfold cost over
    apply total_le
    intro y
    simp only [keep]
    split <;> omega
  rwa [total_zero] at h

variable {F : Host} {A W I : Set67} {D : V → Set67}

/-- Count each neighbour in a subfamily exactly once. -/
theorem Family.into_zone (f : Family F A W D) (s : ∀ x, I x → A x) (y : V) :
    (into F (zone W I D) y : Int) = (into F W y : Int) +
      over I (fun x => (into F (D x) y : Int)) := by
  unfold into over
  simp only [← indicator, take_out]
  rw [transpose (fun x z => keep (I x) (keep (D x z ∧ F.adj y z) 1)), ← total_add]
  apply total_congr
  intro z
  let S := fun x => I x ∧ D x z ∧ F.adj y z
  have eq : Exterior41.total (fun x => keep (I x) (keep (D x z ∧ F.adj y z) 1)) =
      (count S : Int) := by
    rw [← indicator]
    exact total_congr fun x => by simp only [S,keep]; grind
  rw [eq]
  by_cases h : ∃ x, S x
  · obtain ⟨x,hx,dx,ex⟩ := h
    have oneS : S = fun i => i = x := by
      funext i
      exact propext ⟨fun h => f.unique i x z (s i h.1) (s x hx) h.2.1 dx,
        fun e => e.symm ▸ (show S x from ⟨hx,dx,ex⟩)⟩
    have zz : zone W I D z := .inr ⟨x,hx,dx⟩
    simp [keep,zz,ex,f.dis x z (s x hx) dx,oneS,count_singleton]
  · have e : count S = 0 := count_empty fun x hx => h ⟨x,hx⟩
    have zz : zone W I D z ∧ F.adj y z ↔ W z ∧ F.adj y z := by
      refine ⟨?_,fun a => ⟨.inl a.1,a.2⟩⟩
      rintro ⟨a|⟨x,hx,dx⟩,b⟩
      · exact ⟨a,b⟩
      · exact (h ⟨x,hx,dx,b⟩).elim
    simp [zz,e]

/-- Applies at every vertex, including vertices of the private groups. -/
theorem charge (f : Family F A W D) (y : V) :
    over A (fun x => max 0 ((into F (D x) y : Int) - 1)) ≤
      13 - (count A : Int) - (into F W y : Int) := by
  let I := fun x => A x ∧ 0 < into F (D x) y
  have sub : ∀ x, I x → A x := fun _ h => h.1
  have b : count A + into F (zone W I D) y ≤ 13 + count I :=
    f.bound I sub (fun z => zone W I D z ∧ F.adj y z) (fun _ h => h.1)
      (fun u v hu hv uv => f.tf y u v ⟨hu.2,uv,F.symm hv.2⟩)
  have c := f.into_zone sub y
  have eq : over A (fun x => max 0 ((into F (D x) y : Int) - 1)) =
      over I (fun x => (into F (D x) y : Int)) - count I := by
    unfold over
    rw [← indicator,← total_sub]
    apply total_congr
    intro x
    by_cases hx : A x <;> simp [keep,I,hx]
    split <;> omega
  omega

theorem charges (f : Family F A W D) :
    over A (fun x => cost F W (D x)) ≤
      over W (fun y => 13 - (count A : Int) - (into F W y : Int)) := by
  have eq : over A (fun x => cost F W (D x)) =
      over W (fun y => over A (fun x => max 0 ((into F (D x) y : Int) - 1))) := by
    unfold cost over
    simp only [take_out]
    rw [transpose]
    apply total_congr
    intro y
    apply total_congr
    intro x
    by_cases a : A x <;> by_cases b : W y <;> simp [keep,a,b]
  rw [eq]
  unfold over
  apply total_le
  intro y
  by_cases hy : W y
  · simp only [keep,if_pos hy]
    exact charge f y
  · simp [keep,hy]

/-- Each group can be charged for all but two of its positions.
Counting one unit for each empty group is safe in this estimate. -/
theorem charged_budget (f : Family F A W D)
    (h : ∀ x, A x → (count (D x) : Int) ≤ 2 + cost F W (D x)) :
    budget A D ≤ 2 * (count A : Int) +
      over W (fun y => 13 - (count A : Int) - (into F W y : Int)) := by
  have b : budget A D ≤ Exterior41.total (fun x => keep (A x) 2) +
      over A (fun x => cost F W (D x)) := by
    unfold budget over
    rw [← total_add]
    apply total_le
    intro x
    by_cases hx : A x
    · have := cost_nonneg F W (D x)
      have := h x hx
      simp only [keep,if_pos hx]
      omega
    · simp [keep,hx]
  rw [total_keep] at b
  have := charges f
  omega

end Erdos151.Order67.Private41
