import order67_lean.master.FloorTen
import order67_lean.histogram27.Mantel

/-! Removing independent degree-five vertices and a disjoint set of
higher vertices with no edges to the fives. Only the edges inside the
higher set can have been counted twice. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

theorem remove_bound {F : Host} {P S T U : Set67} (h : Ten117 F P)
    (s : ∀ i, S i → P i)
    (t : ∀ i, T i → classAt F P 5 i)
    (u : ∀ i, U i → P i ∧ 6 ≤ into F P i)
    (st : ∀ i, S i → ¬ T i)
    (su : ∀ i, S i → ¬ U i)
    (tu : ∀ i, T i → ¬ U i)
    (ind : Independent F T)
    (miss : ∀ i j, T i → U j → ¬ F.adj i j) :
    let R := fun i => P i ∧ ¬ S i ∧ ¬ T i ∧ ¬ U i
    mass F R R + 10 * (count T : Int) + 12 * count U ≤
      234 + (count U : Int) * (count U : Int) / 2 := by
  intro R
  let D := fun i => T i ∨ U i
  let Q := fun i => P i ∧ ¬ D i
  have sub (i) (p : D i) : P i :=
    p.elim (fun q => (t i q).1) (fun q => (u i q).1)
  have parts (A : Set67) : mass F P A = mass F Q A + mass F D A := by
    unfold mass
    rw [←total_add]
    apply total_congr
    intro i
    by_cases g : D i
    · simp [keep,Q,g,sub i g]
    simp [keep,Q,g]
  have internal : mass F D D ≤ mass F U U := by
    apply Exterior41.total_le
    intro i
    by_cases a : T i
    · have z : into F D i = 0 := count_empty fun j e =>
        e.1.elim (fun b => ind i j a b e.2) (fun b => miss i j a b e.2)
      simp [keep,z,tu i a]
    by_cases b : U i
    · have le : into F D i ≤ into F U i :=
        count_mono fun j e => ⟨e.1.resolve_left (fun v => miss j i v b (F.symm e.2)),e.2⟩
      simpa [keep,D,b] using le
    simp [keep,D,a,b]
  have incident : (count T : Int) * 5 + (count U : Int) * 6 ≤ mass F D P := by
    rw [←total_keep,←total_keep,←total_add]
    apply Exterior41.total_le
    intro i
    by_cases a : T i
    · simp [keep,D,a,tu i a,(t i a).2]
    by_cases b : U i
    · have := (u i b).2
      simp only [keep,D,if_neg a,if_pos b,if_pos (show T i ∨ U i from .inr b)]
      omega
    simp [keep,D,a,b]
  have q (i) : Q i ↔ R i ∨ S i := by
    constructor
    · intro p
      by_cases a : S i
      · exact .inr a
      exact .inl ⟨p.1,a,fun b => p.2 (.inl b),fun b => p.2 (.inr b)⟩
    rintro (p|p)
    · exact ⟨p.1,fun v => v.elim p.2.2.1 p.2.2.2⟩
    exact ⟨s i p,fun v => v.elim (st i p) (su i p)⟩
  have rem : mass F R R ≤ mass F Q Q := by
    apply Exterior41.total_le
    intro i
    by_cases a : R i
    · have le : into F R i ≤ into F Q i :=
        count_mono fun j e => ⟨(q j).2 (.inl e.1),e.2⟩
      simpa [keep,a,(q i).2 (.inl a)] using le
    by_cases b : Q i
    · simp [keep,a,b]
    simp [keep,a,b]
  have bound := Weighted27.mantel h.triangleFree U
  have pp := parts P
  have pq := parts Q
  have pd := parts D
  rw [mass_symm F Q P,h.size] at pp
  rw [mass_symm F P D,mass_symm F Q D] at pd
  omega

end Erdos151.Order67.Master.Sparse
