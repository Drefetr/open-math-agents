import PriorityRun175

namespace Erdos151.Cap21.Priority
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {D : Fin n → Finset (Fin n)} {z x : Fin n} {p : ℤ}

/-- All initially inactive vertices survive to the terminal trial. -/
theorem Run.outside179 (s : Run 21 20 16 G T z D univ k p) :
    univ \ liveSet G univ ⊆ T.erase z := by
  intro y hy
  by_contra miss
  have hx := (s.chosen (mem_sdiff.mpr ⟨mem_univ _,miss⟩)).2
  exact (mem_sdiff.mp hy).2
    (liveSet_subset (subset_univ _) (mem_filter.mpr ⟨hx.mem,hx⟩))

/-- Ranges for the two integer labels on a chosen row. Only the original
active bare contacts can disappear before this vertex is selected. -/
theorem Run.labels179 (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (hx : x ∈ univ \ T.erase z) :
    0 ≤ extraAt G (D x) x ∧ extraAt G (D x) x ≤ extraAt G univ x ∧
    into (bare G) (univ \ liveSet G univ) x ≤ into (bare G) (D x) x ∧
    into (bare G) (D x) x ≤ into (bare G) univ x ∧
    extraAt G (D x) x + into (bare G) (D x) x ≤ 13 ∧
    levelAt 21 G D x = 2*extraAt G (D x) x + into (bare G) (D x) x := by
  obtain ⟨sub,live⟩ := s.chosen hx
  have mem : x ∈ liveSet G (D x) := mem_filter.mpr ⟨live.mem,live⟩
  obtain ⟨nn,lim⟩ := deficit_bounds h4 cap mem
  have outside := s.outside179.trans ((erase_subset z T).trans sub)
  refine ⟨nn,?_,into_mono _ outside _,into_mono _ (subset_univ _) _,?_,?_⟩
  · unfold extraAt
    have := into_mono (markedGraph G) (liveSet_subset (G := G) (subset_univ (D x))) x
    omega
  · unfold deficit at lim
    omega
  · unfold levelAt priorityScore
    omega

private theorem terminal_positive (s : Run 21 20 16 G T z D univ k p) :
    ∃ y ∈ liveSet G T, 1 ≤ extraAt G T y := by
  by_contra! low
  have bound : energy G T ≤ ∑ _y ∈ liveSet G T, (0:ℤ) := by
    rw [energy_sum]
    exact sum_le_sum fun y hy => show extraAt G T y ≤ 0 from by have := low y hy; omega
  rw [sum_const_zero] at bound
  have := s.last.2.2.2.1
  omega

/-- The score maximum just before the last deletion lies in a fixed
25-element range. Every earlier deletion attains at least that value
since its choice maximises the score over a superset of these live rows. -/
theorem Run.peak175 (s : Run 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    ∃ m : ℤ, 2 ≤ m ∧ m ≤ 26 ∧
      (∀ y ∈ liveSet G T, -m ≤ priorityScore 21 G T y) ∧
      (∀ x ∈ univ \ T, m ≤ levelAt 21 G D x) ∧
      levelAt 21 G D z ≤ m := by
  obtain ⟨_,last,lo,_,atZ⟩ := s.last
  have live : z ∈ liveSet G T := mem_filter.mpr ⟨last.mem,last⟩
  obtain ⟨v,hv,least⟩ := exists_min_image _ (priorityScore 21 G T) ⟨z,live⟩
  refine ⟨-priorityScore 21 G T v,?_,?_,?_,?_,?_⟩
  · obtain ⟨y,hy,high⟩ := terminal_positive s
    have score := least y hy
    have bareBound := into_nonneg (bare G) T y
    unfold priorityScore at score ⊢
    omega
  · have bound := (deficit_bounds h4 cap hv).2
    have bareBound := into_nonneg (bare G) T v
    unfold deficit at bound
    unfold priorityScore
    omega
  · simpa only [neg_neg] using least
  · intro x hx
    obtain ⟨sub,_,sel⟩ := s.pre hx
    exact neg_le_neg ((sel v (liveSet_subset sub hv)).trans (priority_mono sub 21 G v))
  · unfold levelAt
    rw [atZ]
    exact neg_le_neg (least z live)
#print axioms Run.labels179
#print axioms Run.peak175
end
end Erdos151.Cap21.Priority
