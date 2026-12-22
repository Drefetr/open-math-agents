import Order67ZeroMarkDegreeFiveLabel

/-! The forced complementary discard pair at the exceptional degree-five row. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- In an actual pairing on four entrants, using one pair consumes its
two vertices, so the other two entrants share a discard slot. -/
theorem ActualLowMaskPairing.complement_of_two_known_pairs
    {I K H good : Finset (Fin n)} {pair : Fin n → Finset (Fin n)}
    {l u v a b : Fin n}
    (hPair : ActualLowMaskPairing G I K H good pair)
    (hl : l ∈ I \ K) (hu : u ∈ pair l) (hv : v ∈ pair l) (huv : u ≠ v)
    (hab : a ≠ b) (hDisjoint : Disjoint ({u, v} : Finset (Fin n)) {a, b})
    (hEntrants : K \ I = ({u, v} : Finset (Fin n)) ∪ {a, b}) :
    ∃ l' ∈ I \ K, l' ≠ l ∧ a ∈ pair l' ∧ b ∈ pair l' := by
  classical
  have hKnown : ({u, v} : Finset (Fin n)) = pair l := by
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · rw [(hPair.pairs l hl).1]
      simp [huv]
  have ha : a ∈ K \ I := by rw [hEntrants]; simp
  obtain ⟨l', ⟨hl', ha'⟩, _⟩ := hPair.uniqueAnchor a ha
  have hDifferent : l' ≠ l := by
    intro h
    subst l'
    rw [← hKnown] at ha'
    exact Finset.disjoint_left.mp hDisjoint ha' (by simp)
  have hSubset : pair l' ⊆ ({a, b} : Finset (Fin n)) := by
    intro w hw
    have hNew := (hPair.pairs l' hl').2.1 hw
    have hChoice := mem_union.mp (hEntrants ▸ hNew)
    refine hChoice.resolve_left fun hwKnown => ?_
    rw [hKnown] at hwKnown
    exact hDifferent ((hPair.uniqueAnchor w hNew).unique ⟨hl', hw⟩ ⟨hl, hwKnown⟩)
  have hOther := eq_of_subset_of_card_le hSubset (by
    rw [(hPair.pairs l' hl').1]
    simp [hab])
  exact ⟨l', hl', hDifferent, ha', by simp [hOther]⟩

/-- The exceptional source-12 support cannot pair its first two entrants.
That would force its other pair, whose low has three contacts at a
zero-allowance source-9 terminal. -/
theorem zero_mark_degree_five_exceptional_first_pair_conflict
    {I K12 K9 H good : Finset (Fin n)} {pair : Fin n → Finset (Fin n)}
    {l center u v a b : Fin n}
    (hPair : ActualLowMaskPairing G I K12 H good pair)
    (hl : l ∈ I \ K12) (hu : u ∈ pair l) (hv : v ∈ pair l) (huv : u ≠ v)
    (hab : a ≠ b) (hDisjoint : Disjoint ({u, v} : Finset (Fin n)) {a, b})
    (hEntrants : K12 \ I = ({u, v} : Finset (Fin n)) ∪ {a, b})
    (hDiscardLow : ∀ z ∈ I \ K12, z ∉ H)
    (hInd9 : G.IsIndepSet K9)
    (hZero9 : (∑ z ∈ (univ \ H) \ K9, (bareContacts G K9 z - 2)) = 0)
    (hCenterH : center ∈ H) (hOld : ∀ z ∈ I, Bare G center z)
    (hGoodA : a ∈ good) (hGoodB : b ∈ good)
    (hA : a ∈ K9 ∩ H) (hB : b ∈ K9 ∩ H) (hCenter : center ∈ K9 ∩ H)
    (hDistinctA : center ≠ a) (hDistinctB : center ≠ b) : False := by
  obtain ⟨l', hl', _, ha', hb'⟩ := hPair.complement_of_two_known_pairs
    hl hu hv huv hab hDisjoint hEntrants
  exact zero_mark_degree_five_exceptional_pair_conflict hPair hInd9 hZero9
    hCenterH hOld (mem_sdiff.mpr ⟨hl', hDiscardLow l' hl'⟩) ha' hb'
    hGoodA hGoodB hA hB hCenter ⟨hDistinctA, hDistinctB, hab⟩

end Erdos151.Order67
