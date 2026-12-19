import order67_lean.exterior41.Elimination
import order67_lean.exterior41.Triangles

/-! The triangle count dominates the edge count for every minimal
noncolourable graph on these labels. Only minimality is used. -/

namespace Erdos151.Order67.Exterior41
open Reduction
open scoped Classical

abbrev Index3 := V × V × V

def collect {α : Type} (f : V → List α) := (List.finRange 67).flatMap f

theorem collect_length {α : Type} (f : V → List α) :
    ((collect f).length : Int) = total (fun x => ((f x).length : Int)) := by
  unfold collect total
  induction List.finRange 67 with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,Int.natCast_add,ih,List.map_cons,List.sum_cons]

noncomputable def triangleList (Q : Host) : List Index3 :=
  collect fun x => collect fun y => collect fun z =>
    if x.val < y.val ∧ y.val < z.val ∧ Tri Q x y z then [(x,y,z)] else []

theorem list_size (Q : Host) : ((triangleList Q).length : Int) = triangles Q := by
  unfold triangleList triangles triple
  simp only [collect_length]
  refine total_congr fun x => total_congr fun y => total_congr fun z => ?_
  unfold increasing keep
  split <;> simp

theorem in_list {Q : Host} {x y z : V} (xy : x.val < y.val) (yz : y.val < z.val)
    (t : Tri Q x y z) : (x,y,z) ∈ triangleList Q := by
  unfold triangleList collect
  refine List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange _,List.mem_flatMap.mpr ⟨z,List.mem_finRange _,?_⟩⟩⟩
  rw [if_pos ⟨xy,yz,t⟩]
  exact List.mem_cons_self ..

def edgeMask (Q : Host) : Coordinates := fun x y => Q.adj x y ∧ x < y

def value (f : Vector) (x y : V) := f x y + f y x

def equation (t : Index3) (f : Vector) :=
  value f t.1 t.2.1 + value f t.2.1 t.2.2 + value f t.2.2 t.1

theorem equation_linear (t : Index3) : homogeneous (equation t) := by
  intro a b f g
  simp only [equation,value,combine,Int.mul_add]
  omega

theorem all_triangles {Q : Host} {f : Vector}
    (solution : ∀ i ∈ triangleList Q, equation i f = 0) {x y z : V} (t : Tri Q x y z) :
    value f x y + value f y z + value f z x = 0 := by
  have ne (a b) (ab : Q.adj a b) : a.val ≠ b.val :=
    fun h => Q.loopless b (Fin.ext h ▸ ab)
  have := ne x y t.1
  have := ne y z t.2.1
  have := ne z x t.2.2
  have rev : Tri Q x z y := ⟨Q.symm t.2.2,Q.symm t.2.1,Q.symm t.1⟩
  have sort : (x,y,z) ∈ triangleList Q ∨ (y,z,x) ∈ triangleList Q ∨
      (z,x,y) ∈ triangleList Q ∨ (x,z,y) ∈ triangleList Q ∨
      (z,y,x) ∈ triangleList Q ∨ (y,x,z) ∈ triangleList Q := by
    by_cases xy : x.val < y.val
    · by_cases yz : y.val < z.val
      · exact .inl (in_list xy yz t)
      by_cases xz : x.val < z.val
      · exact .inr (.inr (.inr (.inl (in_list xz (by omega) rev))))
      exact .inr (.inr (.inl (in_list (by omega) xy t.rotate.rotate)))
    · by_cases zx : z.val < x.val
      · by_cases zy : z.val < y.val
        · exact .inr (.inr (.inr (.inr (.inl (in_list zy (by omega) rev.rotate)))))
        exact .inr (.inl (in_list (by omega) zx t.rotate))
      exact .inr (.inr (.inr (.inr (.inr (in_list (by omega) (by omega) rev.rotate.rotate)))))
  rcases sort with h|h|h|h|h|h <;>
    have eq := solution _ h <;> simp only [equation,value] at eq ⊢ <;> omega

def encode (a : Int) : Option Bool :=
  if a < 0 then some false else if 0 < a then some true else none

theorem negative (a : Int) : encode a = some false ↔ a < 0 := by
  unfold encode
  split <;> simp_all

theorem positive (a : Int) : encode a = some true ↔ 0 < a := by
  unfold encode
  (repeat' split) <;> simp_all <;> omega

theorem triangle_rank {Q : Host} (m : Minimal Q) : Rank Q := by
  rw [rank_iff]
  apply Int.le_of_not_gt
  intro fail
  have more : ((triangleList Q).length : Int) < dimension (edgeMask Q) := by
    rw [list_size]
    rw [edge_total] at fail
    exact fail
  obtain ⟨f,hf,⟨x,y,ne⟩,solution⟩ := kernel (triangleList Q) (edgeMask Q) equation
    equation_linear more
  have xy : edgeMask Q x y := Classical.byContradiction fun n => ne (hf x y n)
  have yx : f y x = 0 := hf y x (fun h => Nat.lt_irrefl _ (Nat.lt_trans xy.2 h.2))
  let s := fun a b => encode (value f a b)
  have some_edge : ∃ b, s x y = some b := by
    by_cases h : f x y < 0
    · exact ⟨false,(negative _).mpr (by unfold value; omega)⟩
    · exact ⟨true,(positive _).mpr (by unfold value; omega)⟩
  obtain ⟨b,hit⟩ := some_edge
  have signing : Admissible Q s := by
    refine ⟨fun i j => by simp only [s,value,Int.add_comm],?_,?_,⟨x,y,b,hit⟩⟩
    · intro i j col h
      apply Classical.byContradiction
      intro no
      have a := hf i j (fun e => no e.1)
      have d := hf j i (fun e => no (Q.symm e.1))
      simp [s,value,a,d,encode] at h
    · intro i j k t
      have := all_triangles solution t
      simp only [Has,s,negative,positive]
      omega
  have z := m.avoids (fun _ _ h => h) signing xy.1
  rw [hit] at z
  contradiction

end Erdos151.Order67.Exterior41
