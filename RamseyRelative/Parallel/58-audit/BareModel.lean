import OuterCap
import Mathlib.Data.Fintype.Prod

/-!
The grouped hypotheses have a direct finite realization for each design.
This is a terminal triangle-free graph, without a marked host, roots or route.
Its classes have sizes m except for the zero class of size m−1.
-/

namespace Price58
open Finset

variable {V : Type} [DecidableEq V] {h : ℕ}

private theorem index_tri (D : Design V h) {i j l : V}
    (ij : j ∈ D.N i) (il : l ∈ D.N i) : l ∉ D.N j := by
  intro jl
  by_cases hi : i ∈ D.S
  · have a : D.A D.S := D.origin ▸ D.star _ D.not_zero
    have hj : j ∉ D.S := disjoint_left.mp (D.independent _ (.inl a) i hi) ij
    have ji := (D.symmetric _ _).mp ij
    exact disjoint_left.mp (D.independent _ (.inl (D.star _ hj)) _ ji) il jl
  exact disjoint_left.mp (D.independent _ (.inl (D.star _ hi)) _ ij) jl il

/-- Uniform bare class model of the grouped interface. -/
theorem bare_model [Fintype V] (D : Design V h) (m : ℕ) (large : D.S.card+4 < m) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (P : Grouped D U (D.S.card*m)),
      Nonempty (Outer P) ∧ P.H.TriangleFree ∧ ∀ i, 3 ≤ (P.cls i).card := by
  let n := fun i : V => if i = D.zero then m-1 else m
  have small (i : V) : n i ≤ m := by unfold n; split <;> omega
  let U := {p : V × Fin m // p.2.val < n p.1}
  let tag (u : U) := u.val.1
  let cls (i : V) := (univ : Finset U).filter fun u => tag u = i
  have mem (u : U) (i : V) : u ∈ cls i ↔ tag u = i := by simp [cls]
  have sizes (i : V) : (cls i).card = n i := by
    let f (j : Fin (n i)) : U :=
      ⟨(i, ⟨j.val, lt_of_lt_of_le j.isLt (small i)⟩), j.isLt⟩
    have e : cls i = univ.image f := by
      ext u
      rw [mem, mem_image]
      constructor
      · obtain ⟨⟨v, j⟩, hp⟩ := u
        change v = i → _
        rintro rfl
        exact ⟨⟨j.val,hp⟩, mem_univ _, rfl⟩
      · rintro ⟨j, -, rfl⟩
        rfl
    have inj : Function.Injective f := fun p q e => Fin.ext
      (congrArg (fun u : U => u.val.2.val) e)
    rw [e, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let H : Graph U := {
    adj := fun x y => tag y ∈ D.N (tag x)
    symm := fun e => (D.symmetric _ _).mp e
    loop := fun x => D.loopless (tag x)
  }
  have tri : H.TriangleFree := fun p q => index_tri D p q
  have free (t : Finset V) (ht : D.A t ∨ D.B t) : H.Free (t.biUnion cls) := by
    intro x hx y hy e
    obtain ⟨i, hi, xi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, yj⟩ := mem_biUnion.mp hy
    apply disjoint_left.mp (D.independent _ ht _ hi) _ hj
    change tag y ∈ D.N (tag x) at e
    rwa [(mem _ _).mp xi, (mem _ _).mp yj] at e
  have guards (x : U) (hx : x ∈ cls D.zero) (y : U) (hy : y ∈ cls D.zero) :
      H.Protected h x y := by
    have ex := (mem _ _).mp hx
    have ey := (mem _ _).mp hy
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt D.large)
    have ne : i ≠ D.zero := ne_of_mem_of_not_mem hi D.not_zero
    refine ⟨?_, cls i, ?_, ?_⟩
    · change tag y ∉ D.N (tag x)
      rw [ex, ey, D.origin]
      exact D.not_zero
    · rw [sizes]
      simp only [n, if_neg ne]
      have := D.large
      omega
    · intro z hz
      change tag z ∈ D.N (tag x) ∧ tag z ∈ D.N (tag y)
      rw [ex, ey, D.origin, (mem _ _).mp hz]
      exact ⟨hi,hi⟩
  let P : Grouped D U (D.S.card*m) := {
    H := H
    cls := cls
    layer := fun _ => ∅
    M := ∅
    W := ∅
    tag := tag
    k := 0
    m := m
    link := fun _ _ => False
    capacity := rfl
    cls_tag := fun i x hx => (mem _ _).mp hx
    layer_tag := by simp
    layer_apart := by simp
    cls_apart := by simp
    cls_W := by simp
    cls_size := fun j hj => by simp [sizes, n, hj]
    zero_size := by rw [sizes]; simp [n]; omega
    cls_edges := by
      intro i j ij x hx y hy
      change tag y ∈ D.N (tag x)
      rwa [(mem _ _).mp hx, (mem _ _).mp hy]
    sees_W := by simp
    prescribed := fun _ _ _ _ _ _ => ⟨∅, by simp⟩
    a_free := fun t a => free t (.inl a)
    a_cross := by simp
    b_free := fun t b => by simpa using free t (.inr b)
    guards := fun x hx y hy _ => guards x (by simpa using hx) y (by simpa using hy)
    opposite := by simp
    witness := by simp
    response := fun _ _ _ _ _ _ _ _ _ => ⟨∅, by simp [Graph.Free]⟩
  }
  let o : Outer P := {
    extra := ∅
    slack := by simpa [P] using large
    cover := fun x h => False.elim (h (tag x) ((mem _ _).mpr rfl))
    parts := empty_subset _
    repeatCover := by simp [P]
    oneCap := by
      intro i hi s _ sub
      have e : s = ∅ := by simpa [P] using sub
      simp [e]
    markerCap := by
      intro s _ sub
      have e : s = ∅ := by simpa [P] using sub
      simp [e]
  }
  exact ⟨U, inferInstance, inferInstance, P, ⟨o⟩, tri, o.class_large⟩

end Price58
