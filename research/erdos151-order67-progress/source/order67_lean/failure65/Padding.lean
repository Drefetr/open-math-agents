import order67_lean.failure65.Budget
import order67_lean.failure65.Codes

/-! Add ambient isolates to reach the eleven-position census. The induced
edge budget is unchanged on deleting any of the added positions. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {K : Host} {W X : Set67}

/-- All supported vertices off X are present and all extra vertices
outside X are isolated. Hence the same edge accounting holds. -/
theorem padded_edges (cover : ∀ i, support K i → ¬ X i → W i) (out : ∀ i, W i → ¬ X i) :
    edges (cut K W) + edges (cut K X) + mass K X W = edges K := by
  have eq : cut K W = cut K (free K X) :=
    Graph.ext (fun i j e =>
      ⟨e.1,⟨⟨j,e.1⟩,out i e.2.1⟩,⟨⟨i,K.symm e.1⟩,out j e.2.2⟩⟩)
      (fun i j e => ⟨e.1,cover i e.2.1.1 e.2.1.2,cover j e.2.2.1 e.2.2.2⟩)
  have same : mass K X W = mass K (free K X) X := by
    rw [mass_symm K (free K X) X]
    apply total_congr
    intro i
    have e : into K W i = into K (free K X) i :=
      Nat.le_antisymm (count_mono (fun j h => ⟨⟨⟨i,K.symm h.2⟩,out j h.1⟩,h.2⟩))
        (count_mono (fun j h => ⟨cover j h.1.1 h.1.2,h.2⟩))
    exact congrArg (fun n : Nat => keep (X i) n) e
  rw [eq,same,partition_edges K X]
  omega

theorem pad_free (room : count X + 11 ≤ 67) (few : count (free K X) ≤ 10) :
    ∃ W : Set67, count W = 11 ∧ (∀ i, support K i → ¬ X i → W i) ∧
      (∀ i, W i → ¬ X i) ∧ ∃ v, W v ∧ ¬ support K v := by
  let S := fun i => ¬ X i ∧ ¬ support K i
  have comp : 67 ≤ count X + count (complement X) := by
    have b := count_cover_le (U := fun _ => True) (S := X) (T := complement X)
      (fun i _ => Classical.em (X i))
    rwa [count_all] at b
  have bound : count (complement X) ≤ count (free K X) + count S :=
    count_cover_le fun i ni => (Classical.em (support K i)).imp
      (fun s => ⟨s,ni⟩) (fun h => ⟨ni,h⟩)
  obtain ⟨P,sub,size⟩ := select (P := S) (k := 11 - count (free K X)) (by omega)
  let W := fun i => free K X i ∨ P i
  have someP : ∃ v, P v := by
    apply Classical.byContradiction
    intro h
    have := count_empty (S := P) (fun i pi => h ⟨i,pi⟩)
    omega
  obtain ⟨v,pv⟩ := someP
  refine ⟨W,?_,fun _ s ni => .inl ⟨s,ni⟩,
    fun i h => h.elim (fun e => e.2) (fun e => (sub i e).1),v,.inr pv,(sub v pv).2⟩
  have upper : count W ≤ count (free K X) + count P := count_cover_le (fun _ h => h)
  have lower : count (free K X) + count P ≤ count W :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun i a b => (sub i b).2 a.1)
  omega

end Erdos151.Order67.Failure
