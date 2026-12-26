import Selection

/-!
The last live maximum is a common threshold for the selected rows.
The terminal vertex is allowed to be below this threshold. The nineteen
other live rows are tagged survivors of the final deletion.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {D : Fin n → Finset (Fin n)} {z x : Fin n} {p : ℤ}

/-- All initially inactive vertices survive to the terminal trial. -/
theorem Series.outside179 (s : Series 21 20 16 G T z D univ k p) :
    univ \ liveSet G univ ⊆ T.erase z := by
  intro y hy
  by_contra miss
  have hx := (s.chosen (mem_sdiff.mpr ⟨mem_univ _,miss⟩)).2
  exact (mem_sdiff.mp hy).2
    (liveSet_subset (subset_univ _) (mem_filter.mpr ⟨hx.mem,hx⟩))

/-- Ranges for the two integer labels on a chosen row. Only the original
active bare contacts can disappear before this vertex is selected. -/
theorem Series.labels179 (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (hx : x ∈ univ \ T.erase z) :
    0 ≤ extraAt G (D x) x ∧ extraAt G (D x) x ≤ extraAt G univ x ∧
    into (bare G) (univ \ liveSet G univ) x ≤ into (bare G) (D x) x ∧
    into (bare G) (D x) x ≤ into (bare G) univ x ∧
    extraAt G (D x) x + into (bare G) (D x) x ≤ 13 ∧
    peakAt 21 G D x = 3*extraAt G (D x) x + 2*into (bare G) (D x) x - 26 := by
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
  · unfold peakAt adaptiveScore gapAt shortfall deficit
    omega

private theorem terminal_positive (s : Series 21 20 16 G T z D univ k p) :
    ∃ y ∈ liveSet G T, 1 ≤ extraAt G T y := by
  by_contra! low
  have bound : energy G T ≤ ∑ _y ∈ liveSet G T, (0:ℤ) := by
    rw [energy_sum]
    exact sum_le_sum fun y hy => show extraAt G T y ≤ 0 from by have := low y hy; omega
  rw [sum_const_zero] at bound
  have := s.last.2.2.2.1
  omega

/-- The score maximum just before the last deletion lies in a fixed
37-element range. Every earlier deletion attains at least that value
since its choice maximises the score over a superset of these live rows. -/
theorem Series.peak179 (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    ∃ m : ℤ, -23 ≤ m ∧ m ≤ 13 ∧
      (∀ y ∈ liveSet G T, -m ≤ adaptiveScore 21 G T y) ∧
      (∀ x ∈ univ \ T, m ≤ peakAt 21 G D x) ∧
      peakAt 21 G D z ≤ m ∧
      19 ≤ ((T.erase z ∩ liveSet G univ).filter fun y =>
        2*into (bare G) (univ \ liveSet G univ) y ≤ m+26).card := by
  obtain ⟨_,last,lo,_,atZ⟩ := s.last
  have live : z ∈ liveSet G T := mem_filter.mpr ⟨last.mem,last⟩
  obtain ⟨v,hv,least⟩ := exists_min_image _ (adaptiveScore 21 G T) ⟨z,live⟩
  refine ⟨-adaptiveScore 21 G T v,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨y,hy,high⟩ := terminal_positive s
    have score := least y hy
    have bareBound := into_nonneg (bare G) T y
    unfold adaptiveScore gapAt shortfall deficit at score ⊢
    omega
  · have bound := (deficit_bounds h4 cap hv).2
    have bareBound := into_nonneg (bare G) T v
    unfold deficit at bound
    unfold adaptiveScore gapAt shortfall deficit
    omega
  · simpa only [neg_neg] using least
  · intro x hx
    obtain ⟨sub,_,sel⟩ := s.pre hx
    exact neg_le_neg ((sel v (liveSet_subset sub hv)).trans (score_mono sub 21 G v))
  · unfold peakAt
    rw [atZ]
    exact neg_le_neg (least z live)
  · have count := card_erase_add_one live
    refine le_trans (show 19 ≤ ((liveSet G T).erase z).card by omega) (card_le_card ?_)
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨ne,(mem_filter.mp mem).1⟩,
      liveSet_subset (subset_univ T) mem⟩,?_⟩
    have lower := into_mono (bare G) (s.outside179.trans (erase_subset z T)) y
    have nn := (deficit_bounds h4 cap mem).1
    have score := least y mem
    unfold adaptiveScore gapAt shortfall deficit at score ⊢
    omega

#print axioms Series.labels179
#print axioms Series.peak179
end
end Erdos151.Adaptive
