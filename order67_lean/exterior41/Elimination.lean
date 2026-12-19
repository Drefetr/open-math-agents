import order67_lean.exterior41.Sums

/-! Integer elimination for more coordinates than homogeneous constraints.
A pivot costs one coordinate. No division or field library is used. -/

namespace Erdos151.Order67.Exterior41
open Reduction

abbrev Coordinates := V → V → Prop
abbrev Vector := V → V → Int

def supportedOn (S : Coordinates) (f : Vector) : Prop :=
  ∀ x y, ¬ S x y → f x y = 0
def nonzero (f : Vector) : Prop := ∃ x y, f x y ≠ 0
def combine (a b : Int) (f g : Vector) : Vector :=
  fun i j => a * f i j - b * g i j
def homogeneous (r : Vector → Int) : Prop :=
  ∀ a b f g, r (combine a b f g) = a * r f - b * r g

noncomputable def dimension (S : Coordinates) :=
  total fun x => total fun y => keep (S x y) 1

theorem remove_coordinate (S : Coordinates) (i j : V) :
    dimension S ≤ dimension (fun x y => S x y ∧ ¬ (x = i ∧ y = j)) + 1 := by
  have unit : total (fun x => total fun y => keep (x = i ∧ y = j) 1) = 1 := by
    have h (x : V) : total (fun y => keep (x = i ∧ y = j) 1) = keep (x = i) 1 := by
      by_cases hx : x = i
      · simp only [hx,true_and,indicator,count_singleton]
        simp [keep]
      · simp [keep,hx]
    rw [total_congr h,indicator,count_singleton]
    rfl
  unfold dimension
  apply Int.le_trans _ (Int.le_of_eq (congrArg (fun n => _ + n) unit))
  rw [← total_add]
  apply total_le
  intro x
  rw [← total_add]
  apply total_le
  intro y
  unfold keep
  by_cases h : S x y <;> by_cases e : x = i ∧ y = j <;> simp [h,e] <;> split <;> omega

theorem pivot_linear {r t : Vector → Int} (hr : homogeneous r) (ht : homogeneous t)
    (p : Vector) : homogeneous (fun f => t (combine (r p) (r f) f p)) := by
  intro a b f g
  unfold homogeneous at hr ht
  simp only [ht,hr,Int.mul_sub,Int.mul_left_comm,Int.mul_comm]
  omega

/-- If the homogeneous system has fewer rows than allowed edge positions,
it has a nonzero integral solution supported on those positions. -/
theorem kernel {α : Type} (l : List α) (S : Coordinates) (r : α → Vector → Int)
    (linear : ∀ i, homogeneous (r i)) (more : (l.length : Int) < dimension S) :
    ∃ f, supportedOn S f ∧ nonzero f ∧ ∀ i ∈ l, r i f = 0 := by
  induction l generalizing S r with
  | nil =>
    have exists_xy : ∃ x y, S x y := by
      apply Classical.byContradiction
      intro empty
      have no (x y) : ¬ S x y := fun h => empty ⟨x,y,h⟩
      simp [dimension,keep,no] at more
    obtain ⟨x,y,h⟩ := exists_xy
    exact ⟨fun i j => keep (S i j) 1,fun _ _ no => by simp [keep,no],
      ⟨x,y,by simp [keep,h]⟩,by simp⟩
  | cons i l ih =>
    rw [List.length_cons,Int.natCast_add,Int.natCast_one] at more
    by_cases can : ∃ p, supportedOn S p ∧ r i p ≠ 0
    · obtain ⟨p,hp,rp⟩ := can
      have nz : nonzero p := by
        apply Classical.byContradiction
        intro no
        have eq : combine 0 0 p p = p := by
          funext x y
          have z : p x y = 0 := Classical.byContradiction fun ne => no ⟨x,y,ne⟩
          simp [combine,z]
        have := linear i 0 0 p p
        rw [eq] at this
        exact rp (by simpa using this)
      obtain ⟨x,y,pivot⟩ := nz
      let S' := fun a b => S a b ∧ ¬ (a = x ∧ b = y)
      let update := fun f => combine (r i p) (r i f) f p
      have less : (l.length : Int) < dimension S' := by
        have := remove_coordinate S x y
        unfold S'
        omega
      obtain ⟨f,hf,nf,zeros⟩ := ih S' (fun j f => r j (update f))
        (fun j => pivot_linear (linear i) (linear j) p) less
      refine ⟨update f,?_,?_,?_⟩
      · intro a b out
        have z := hf a b (fun h => out h.1)
        simp [update,combine,z,hp a b out]
      · by_cases skip : r i f = 0
        · obtain ⟨a,b,neq⟩ := nf
          refine ⟨a,b,?_⟩
          simpa [update,combine,skip] using Int.mul_ne_zero rp neq
        · have z := hf x y (fun h => h.2 ⟨rfl,rfl⟩)
          refine ⟨x,y,?_⟩
          simpa [update,combine,z] using Int.mul_ne_zero skip pivot
      · intro j hj
        rcases List.mem_cons.mp hj with e|mem
        · subst j
          unfold update
          rw [linear i,Int.mul_comm,Int.sub_self]
        · exact zeros j mem
    · obtain ⟨f,hf,nf,zeros⟩ := ih S r linear (by omega)
      refine ⟨f,hf,nf,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with e|mem
      · subst j
        exact Classical.byContradiction fun ne => can ⟨f,hf,ne⟩
      · exact zeros j mem

end Erdos151.Order67.Exterior41
