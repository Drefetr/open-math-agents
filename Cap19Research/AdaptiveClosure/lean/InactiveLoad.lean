import CompareInfra

/-!
Inactive vertices survive every walk. Their final degree sum on the two
untrimmed comparison sides determines exactly the total inactive load
removed by the actual deletions, including marked contacts.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n j : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p a : ℤ}

/-- The inactive part of a host row, in terms of its four initial degrees. -/
def inactiveAt (G : SimpleGraph (Fin n)) (x : Fin n) : ℤ :=
  2 * (into (bare G) univ x - into (bare G) (activeSet G) x) +
    into (markedGraph G) univ x - into (markedGraph G) (activeSet G) x

theorem inactiveAt_eq (G : SimpleGraph (Fin n)) (x : Fin n) :
    inactiveAt G x = weighted G (univ \ activeSet G) x := by
  have parts (F : SimpleGraph (Fin n)) :
      into F (univ \ activeSet G) x + into F (activeSet G) x = into F univ x :=
    sum_sdiff (subset_univ _)
  have := parts (bare G)
  have := parts (markedGraph G)
  unfold inactiveAt weighted
  omega

theorem inactiveAt_nonneg (G : SimpleGraph (Fin n)) (x : Fin n) :
    0 ≤ inactiveAt G x := by
  rw [inactiveAt_eq, weighted]
  have := into_nonneg (bare G) (univ \ activeSet G) x
  have := into_nonneg (markedGraph G) (univ \ activeSet G) x
  omega

theorem walk_erased_sub (w : Walk G j S p a) : univ \ S ⊆ activeSet G := by
  induction w with
  | root => simp
  | @step j P p a x prev hx ih =>
    intro y hy
    by_cases eq : y = x
    · subst y
      have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
      exact (mem_inter.mp (live_in_active live)).2
    exact ih (mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)

/-- Transpose the cut from deleted vertices to a fixed set of roots. -/
theorem load_drop (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    loadOn G T (univ \ S) = loadOn G univ T - loadOn G S T := by
  have transpose (F : SimpleGraph (Fin n)) :
      (∑ x ∈ univ \ S, into F T x) = ∑ y ∈ T, into F (univ \ S) y := by
    unfold into
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      simp only [incidence, F.adj_comm x y]
  unfold loadOn weighted
  rw [sum_add_distrib, ← mul_sum, transpose, transpose, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  have parts (F : SimpleGraph (Fin n)) :
      into F (univ \ S) y + into F S y = into F univ y := sum_sdiff (subset_univ _)
  have := parts (bare G)
  have := parts (markedGraph G)
  omega

/-- Exact inactive budget. This requires only a walk and a terminal colouring. -/
theorem walk_inactive_load {c : Fin n → Fin n → Bool}
    (w : Walk G j S p a) (good : GoodColouring (restrict (markedGraph G) S) c) :
    (∑ x ∈ univ \ S, inactiveAt G x) = loadOn G univ (univ \ activeSet G) -
      ((∑ x ∈ univ \ activeSet G, (graphDegree (side (untrimmed good) false) x : ℤ)) +
       ∑ x ∈ univ \ activeSet G, (graphDegree (side (untrimmed good) true) x : ℤ)) := by
  have inc : univ \ activeSet G ⊆ S := by
    intro x hx
    by_contra miss
    exact (mem_sdiff.mp hx).2 (walk_erased_sub w (mem_sdiff.mpr ⟨mem_univ _,miss⟩))
  rw [sides_active_load inc (untrimmed good), ← load_drop]
  exact sum_congr rfl fun x _ => inactiveAt_eq G x

#print axioms walk_erased_sub
#print axioms walk_inactive_load

end
end Erdos151.Adaptive
