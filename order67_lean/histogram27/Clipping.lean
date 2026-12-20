import order67_lean.histogram27.Prefix
import order67_lean.histogram27.Starts

/-! Restriction to weights through three. The omitted positions still
contribute at least four each to the initial budget. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

def Light (P : Set67) (k : V → Nat) : Set67 := fun x => P x ∧ k x ≤ 3

variable {P : Set67} {k : V → Nat}

theorem clip_cost (P : Set67) (k : V → Nat) :
    (hist k (Light P k)).cost + 4 * ((count P : Int) - (hist k (Light P k)).size) ≤
      cost k P := by
  have sm : ∀ x, Light P k x → k x ≤ 3 := fun _ h => h.2
  rw [cost_eq sm,size_eq sm,Int.mul_sub,Int.mul_comm 4,Int.mul_comm 4,
    ← total_keep,← total_keep]
  unfold cost
  rw [← total_sub,← total_add]
  apply total_le
  intro x
  by_cases hx : P x
  · by_cases l : k x ≤ 3 <;> simp [Light,keep,hx,l] <;> omega
  · simp [Light,keep,hx]

theorem clipped (size : count P = 40) (cheap : cost k P ≤ 101)
    (low : count (fun x => P x ∧ k x ≤ 1) ≤ 13)
    (mid : count (fun x => P x ∧ k x ≤ 2) ≤ 17) : Start (hist k (Light P k)) := by
  have size' : (hist k (Light P k)).size ≤ count P := by
    rw [size_eq (fun _ h => h.2)]
    exact count_mono fun _ h => h.1
  have b := clip_cost P k
  have ab := count_disjoint_le (S := bin k (Light P k) 0) (T := bin k (Light P k) 1)
    (U := fun x => P x ∧ k x ≤ 1)
    (fun _ h => ⟨h.1.1,by rw [h.2]; decide⟩)
    (fun _ h => ⟨h.1.1,Nat.le_of_eq h.2⟩)
    (fun _ h g => by have := h.2; have := g.2; omega)
  have abc := count_disjoint_le (S := fun x => P x ∧ k x ≤ 1) (T := bin k (Light P k) 2)
    (U := fun x => P x ∧ k x ≤ 2)
    (fun _ h => ⟨h.1,Nat.le_succ_of_le h.2⟩)
    (fun _ h => ⟨h.1.1,Nat.le_of_eq h.2⟩)
    (fun _ h g => by have := h.2; have := g.2; omega)
  apply (start_iff_clipped _).mpr
  exact ⟨Nat.le_trans ab low,
    Nat.le_trans (Nat.add_le_add_right ab _) (Nat.le_trans abc mid), by omega, by omega⟩

theorem all_light (size : count P = 40) (h : (hist k (Light P k)).size = 40) :
    Light P k = P := by
  rw [size_eq (fun _ hx => hx.2)] at h
  funext x
  apply propext
  refine ⟨fun hx => hx.1,fun hx => ?_⟩
  apply Classical.byContradiction
  intro no
  have le := count_disjoint_le (S := Light P k) (T := fun i => i = x) (U := P)
    (fun _ a => a.1) (fun _ e => e.symm ▸ hx) (fun _ a e => no (e ▸ a))
  rw [count_singleton] at le
  omega

end Erdos151.Order67.Weighted27
