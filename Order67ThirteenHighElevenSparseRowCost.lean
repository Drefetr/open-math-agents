import Order67ThirteenHighElevenLowWordCoveredRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Dot products and uniform bounds for a certificate's sparse nonnegative row costs. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset

def sparseCost : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (j,v)::cs, k => (if k = j then v else 0) + sparseCost cs k

theorem sparseCost_zero {cs : List (ℕ × ℕ)} {k : ℕ} (hk : k ∉ cs.map Prod.fst) :
    sparseCost cs k = 0 := by
  induction cs with
  | nil => rfl
  | cons head cs ih =>
    rcases head with ⟨j,v⟩
    simp only [List.map_cons,List.mem_cons,not_or] at hk
    simp [sparseCost,hk.1,ih hk.2]

theorem sparseCost_bound {cs : List (ℕ × ℕ)} (hn : (cs.map Prod.fst).Nodup) (k : ℕ) :
    sparseCost cs k ≤ cs.foldl (fun t v => max t v.2) 0 := by
  suffices stronger : ∀ cap, sparseCost cs k ≤ cs.foldl (fun t v => max t v.2) cap by exact stronger 0
  have hg (l : List (ℕ × ℕ)) (c : ℕ) : c ≤ l.foldl (fun t v => max t v.2) c := by
    induction l generalizing c with
    | nil => exact Nat.le_refl _
    | cons v l ih => exact (le_max_left _ _).trans (ih (max c v.2))
  induction cs with
  | nil => intro cap; exact Nat.zero_le _
  | cons w cs ih =>
    rcases w with ⟨j,v⟩
    obtain ⟨hj,hTail⟩ := List.nodup_cons.mp hn
    intro cap
    by_cases h : k = j
    · subst k
      simpa only [sparseCost,if_pos rfl,if_true,sparseCost_zero hj,add_zero,List.foldl_cons] using
        (le_max_right cap v).trans (hg cs (max cap v))
    · simpa only [sparseCost,if_neg h,zero_add,List.foldl_cons] using ih hTail (max cap v)

theorem sparseCost_dot (U : Finset ℕ) (cs : List (ℕ × ℕ)) (f : ℕ → ℕ)
    (hm : ∀ jv ∈ cs, jv.1 ∈ U) :
    (∑ k ∈ U, sparseCost cs k * f k) = (cs.map (fun jv => jv.2 * f jv.1)).sum := by
  induction cs with
  | nil => simp [sparseCost]
  | cons w cs ih =>
    rcases w with ⟨j,v⟩
    have hj : j ∈ U := hm (j,v) List.mem_cons_self
    have hTail := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
    simp only [sparseCost,add_mul,sum_add_distrib,hTail,List.map_cons,List.sum_cons]
    congr 1
    calc
      _ = ∑ k ∈ U, if k = j then v*f j else 0 := by
        apply sum_congr rfl
        intro k _
        split <;> simp_all
      _ = v*f j := by
        rw [← sum_filter]
        have he : U.filter (fun k => k = j) = {j} := by ext k; simp +contextual [hj]
        rw [he,sum_singleton]

#print axioms sparseCost_bound
#print axioms sparseCost_dot
end Erdos151.Order67.RankElevenLowWord
