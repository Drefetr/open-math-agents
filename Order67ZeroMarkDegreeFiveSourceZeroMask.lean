import Order67ZeroMarkDegreeFiveSourceZero
import Order67ZeroMarkDegreeFivePhysicalPairs

/-! A low bare to both source 0 and selected label 7 must also be bare to
one of the new source-0 entrants. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem zeroMarkH5_old_labels (h : ZeroMarkH5Ambient G e) (i : Fin 14) :
    highLabels e (bareNeighborhood G (e i)) = zeroMarkH5Label.neighbors i := by
  ext j
  have hMem : e j ∈ bareNeighborhood G (e i) ↔ Bare G (e i) (e j) := by
    simp [bareNeighborhood]
  exact (mem_highLabels e _ j).trans (hMem.trans (h.bare i j).symm)

/-- If a low is bare to both labels 0 and 7, its physical pair forces a bare
edge to at least one of the other source-0 entrants. -/
theorem zero_mark_h5_source0_common_low_hits_entrant
    (h : ZeroMarkH5Ambient G e) (z : Fin n)
    (hzLow : z ∉ (univ : Finset (Fin 14)).map e)
    (h0 : Bare G (e 0) z) (h7 : Bare G (e 7) z) :
    ∃ i ∈ ({8, 9, 10, 11, 12} : Finset (Fin 14)), Bare G (e i) z := by
  classical
  let I := bareNeighborhood G (e 0)
  let H := (univ : Finset (Fin 14)).map e
  obtain ⟨K, m, hInd, hLocal, hChain, hRows⟩ := zero_mark_h5_source0_terminal h
  have hOldLabels : highLabels e I = zeroMarkH5Label.neighbors 0 :=
    zeroMarkH5_old_labels h 0
  have hSupportCard : (highLabels e K).card = 6 := by
    rcases hRows with ⟨_, hS⟩ | ⟨_, hS⟩ <;> rw [hS] <;> decide
  have hOldCard : (I ∩ H).card = 2 := by
    have hCard := congrArg Finset.card (highLabels_map e I)
    rw [card_map] at hCard
    rw [hOldLabels] at hCard
    have hNeighbors : (zeroMarkH5Label.neighbors 0).card = 2 := by decide
    rw [hNeighbors] at hCard
    exact hCard.symm
  have hNewCard : (K ∩ H).card = 6 := by
    have hCard := congrArg Finset.card (highLabels_map e K)
    rw [card_map] at hCard
    rw [hSupportCard] at hCard
    exact hCard.symm
  have hm : m = 2 := hRows.elim And.left And.left
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    rw [hNewCard, hOldCard, hm]
  obtain ⟨hKeep, hOldHigh, hNew⟩ :=
    enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull
  have hSaturated : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m := by
    rw [sdiff_eq_empty_iff_subset.mpr hKeep, card_empty]
    exact hFull
  obtain ⟨pair, hPair⟩ := ordinary_saturated_high_gain_mask_pairing hChain hSaturated h.low_good
  have hSeven : e 7 ∈ K := by
    have hLabel : (7 : Fin 14) ∈ highLabels e K := by
      rcases hRows with ⟨_, hS⟩ | ⟨_, hS⟩ <;> rw [hS] <;> decide
    exact (mem_highLabels e K 7).mp hLabel
  have hzI : z ∈ I := by simpa [I, bareNeighborhood] using h0
  have hzNotK : z ∉ K := by
    intro hzK
    have hNe : e 7 ≠ z := by
      intro heq
      apply hzLow
      rw [← heq]
      exact mem_map.mpr ⟨7, mem_univ _, rfl⟩
    exact (hInd hSeven hzK hNe) h7.1
  have hzDiscard : z ∈ I \ K := mem_sdiff.mpr ⟨hzI, hzNotK⟩
  obtain ⟨hPairCard, hPairSub, hPairAdj⟩ := hPair.pairs z hzDiscard
  have hEntrantLabels (v : Fin n) (hv : v ∈ pair z) :
      ∃ i ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 14)), v = e i := by
    have hvKI : v ∈ K \ I := hPairSub hv
    obtain ⟨i, _, hvi⟩ := mem_map.mp (hNew hvKI)
    have hiSupport : i ∈ highLabels e K := (mem_highLabels e K i).mpr
      (hvi.symm ▸ (mem_sdiff.mp hvKI).1)
    have hiNotOld : i ∉ zeroMarkH5Label.neighbors 0 := by
      intro hiOld
      have hiHighOld : i ∈ highLabels e I := by rw [hOldLabels]; exact hiOld
      exact (mem_sdiff.mp hvKI).2
        (hvi ▸ ((mem_highLabels e I i).mp hiHighOld))
    rcases hRows with ⟨_, hS⟩ | ⟨_, hS⟩
    · rw [hS] at hiSupport
      have hDiff : i ∈ {6, 7, 8, 10, 12, 13} \ zeroMarkH5Label.neighbors 0 :=
        mem_sdiff.mpr ⟨hiSupport, hiNotOld⟩
      have hiCand : i ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 14)) :=
        (by decide : ({6, 7, 8, 10, 12, 13} : Finset (Fin 14)) \
          zeroMarkH5Label.neighbors 0 ⊆ {7, 8, 9, 10, 11, 12}) hDiff
      exact ⟨i, hiCand, hvi.symm⟩
    · rw [hS] at hiSupport
      have hDiff : i ∈ {6, 7, 9, 11, 12, 13} \ zeroMarkH5Label.neighbors 0 :=
        mem_sdiff.mpr ⟨hiSupport, hiNotOld⟩
      have hiCand : i ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 14)) :=
        (by decide : ({6, 7, 9, 11, 12, 13} : Finset (Fin 14)) \
          zeroMarkH5Label.neighbors 0 ⊆ {7, 8, 9, 10, 11, 12}) hDiff
      exact ⟨i, hiCand, hvi.symm⟩
  have hPairNotSingleton : ∃ v ∈ pair z, v ≠ e 7 := by
    by_contra hNo
    have hEqSeven : ∀ v ∈ pair z, v = e 7 := by
      intro v hv
      by_contra hNe
      exact hNo ⟨v, hv, hNe⟩
    have hSub : pair z ⊆ {e 7} := by
      intro v hv
      simp only [mem_singleton]
      exact hEqSeven v hv
    have hCardLe := card_le_card hSub
    simp at hCardLe
    omega
  obtain ⟨v, hvPair, hvNe⟩ := hPairNotSingleton
  obtain ⟨i, hi, hve⟩ := hEntrantLabels v hvPair
  have hiOther : i ∈ ({8, 9, 10, 11, 12} : Finset (Fin 14)) := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi7 | hiOther
    · exact False.elim (hvNe (hi7 ▸ hve))
    · simpa using hiOther
  have hAdj : G.Adj (e i) z := by
    simpa [hve] using hPairAdj v hvPair
  have hBare : Bare G (e i) z := h.low_good (e i)
    (mem_map.mpr ⟨i, mem_univ _, rfl⟩) z hzLow hAdj
  exact ⟨i, hiOther, hBare⟩

end Erdos151.Order67
