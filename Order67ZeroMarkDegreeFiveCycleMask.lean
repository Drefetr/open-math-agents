import Order67ZeroMarkDegreeFivePhysicalPairs

/-! Propagating a shared low through a saturated cycle terminal. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- At a cycle source, either entrant set forces label 12 into a low
mask that already contains the source and both labels 0 and 7. -/
theorem zero_mark_h5_cycle_terminal_adds_twelve
    (h : ZeroMarkH5Ambient G e) {q : Fin 14} {K : Finset (Fin n)} {l : Fin n}
    (hInd : G.IsIndepSet K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e q)) K 2)
    (hGain : (K ∩ univ.map e).card =
      (bareNeighborhood G (e q) ∩ univ.map e).card + 4)
    (hEntrants : K \ bareNeighborhood G (e q) = {e 0, e 1, e 5, e 12} ∨
      K \ bareNeighborhood G (e q) = {e 6, e 7, e 12, e 13})
    (hl : l ∉ univ.map e)
    (hq : e q ∈ bareHighMask G (univ.map e) l)
    (hZero : e 0 ∈ bareHighMask G (univ.map e) l)
    (hSeven : e 7 ∈ bareHighMask G (univ.map e) l) :
    e 12 ∈ bareHighMask G (univ.map e) l := by
  classical
  let I := bareNeighborhood G (e q)
  let H := (univ : Finset (Fin 14)).map e
  let M := bareHighMask G H l
  have hMember (i : Fin 14) : e i ∈ H := mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hOld : l ∈ I \ H := by
    have hEdge := (mem_bareHighMask.mp hq).2
    exact mem_sdiff.mpr ⟨(h.old q l).mpr
      ⟨hEdge.1.symm, fun ⟨v, h1, h2⟩ => hEdge.2 ⟨v, h2, h1⟩⟩, hl⟩
  obtain ⟨hKeep, _, hNewHigh⟩ :=
    enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  have hFull : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * 2 := by
    rw [sdiff_eq_empty_iff_subset.mpr hKeep, card_empty, Nat.add_zero]
    exact hGain
  obtain ⟨pair, hPair⟩ := ordinary_saturated_high_gain_mask_pairing hChain hFull h.low_good
  have hDisjoint (i j : Fin 14) (hi : e i ∈ M) (hj : j ∈ zeroMarkH5Label.neighbors i) :
      e j ∉ M := by
    intro hLowJ
    exact (ordinary_nonadjacent_of_common_bare_neighbor
      (mem_bareHighMask.mp hi).2 (mem_bareHighMask.mp hLowJ).2) ((h.bare i j).mp hj).1
  have hOne := hDisjoint 7 1 hSeven (by decide)
  have hFive := hDisjoint 7 5 hSeven (by decide)
  have hSix := hDisjoint 0 6 hZero (by decide)
  have hThirteen := hDisjoint 0 13 hZero (by decide)
  change K \ I = {e 0, e 1, e 5, e 12} ∨ K \ I = {e 6, e 7, e 12, e 13} at hEntrants
  have hHit : ((K ∩ H) ∩ M).Nonempty := by
    rcases hEntrants with hA | hB
    · have he : e 0 ∈ K \ I := by rw [hA]; simp
      exact ⟨e 0, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp he).1, hMember 0⟩, hZero⟩⟩
    · have he : e 7 ∈ K \ I := by rw [hB]; simp
      exact ⟨e 7, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp he).1, hMember 7⟩, hSeven⟩⟩
  have hlSlot := (mem_sdiff.mp (hPair.hit_old_low hInd hOld hHit).1).1
  obtain ⟨hCard, hSubset, _⟩ := hPair.pairs l hlSlot
  have hPairMask : pair l ⊆ M := fun v hv =>
    hPair.goodInMask l (mem_sdiff.mpr ⟨hlSlot, hl⟩) (mem_inter.mpr ⟨hv, hNewHigh (hSubset hv)⟩)
  by_contra hTwelve
  rcases hEntrants with hA | hB
  · have hSingleton : pair l ⊆ ({e 0} : Finset (Fin n)) := by
      intro v hv
      have hPoss := hSubset hv
      rw [hA, mem_insert, mem_insert, mem_insert, mem_singleton] at hPoss
      rcases hPoss with rfl | rfl | rfl | rfl
      · simp
      · exact (hOne (hPairMask hv)).elim
      · exact (hFive (hPairMask hv)).elim
      · exact (hTwelve (hPairMask hv)).elim
    have hBound := card_le_card hSingleton
    rw [hCard, card_singleton] at hBound
    omega
  · have hSingleton : pair l ⊆ ({e 7} : Finset (Fin n)) := by
      intro v hv
      have hPoss := hSubset hv
      rw [hB, mem_insert, mem_insert, mem_insert, mem_singleton] at hPoss
      rcases hPoss with rfl | rfl | rfl | rfl
      · exact (hSix (hPairMask hv)).elim
      · simp
      · exact (hTwelve (hPairMask hv)).elim
      · exact (hThirteen (hPairMask hv)).elim
    have hBound := card_le_card hSingleton
    rw [hCard, card_singleton] at hBound
    omega

end Erdos151.Order67
