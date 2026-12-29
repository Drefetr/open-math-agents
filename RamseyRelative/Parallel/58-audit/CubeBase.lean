import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

namespace Price58
open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

def dist (x y : Finset α) : ℕ := (x ∆ y).card

def ball (s : Finset α) (k : ℕ) (c : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun y => dist y c ≤ k

@[simp] theorem mem_ball {x c s : Finset α} {k : ℕ} :
    x ∈ ball s k c ↔ x ⊆ s ∧ dist x c ≤ k := by simp [ball]

theorem dist_translate (x y c : Finset α) : dist (x ∆ c) (y ∆ c) = dist x y := by
  unfold dist
  congr 1
  ext
  simp only [mem_symmDiff]
  tauto

theorem dist_comm (x y : Finset α) : dist x y = dist y x := by
  rw [dist, dist, symmDiff_comm]

@[simp] theorem dist_empty (x : Finset α) : dist x ∅ = x.card := by
  simp [dist, Finset.symmDiff_def]

theorem card_ball {s c : Finset α} (hc : c ⊆ s) (k : ℕ) :
    (ball s k c).card = (ball s k ∅).card := by
  have flip (x : Finset α) : x ∆ c ∆ c = x := by
    ext
    simp only [mem_symmDiff]
    tauto
  refine card_bij' (fun x _ => x ∆ c) (fun x _ => x ∆ c) ?_ ?_
    (fun x _ => flip x) (fun x _ => flip x)
  · intro x hx
    obtain ⟨hs, hd⟩ := mem_ball.mp hx
    exact mem_ball.mpr ⟨symmDiff_subset_union.trans (union_subset hs hc), by
      rw [dist_empty]; exact hd⟩
  · intro x hx
    obtain ⟨hs, hd⟩ := mem_ball.mp hx
    exact mem_ball.mpr ⟨symmDiff_subset_union.trans (union_subset hs hc), by
      rw [dist, flip]; rwa [dist_empty] at hd⟩

end Price58
