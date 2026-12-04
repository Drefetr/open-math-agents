import Order67ZeroMarkDegreeFiveArchiveBudgets
import Order67ZeroMarkDegreeFiveArchivePools
import Order67ZeroMarkDegreeFiveArchiveTerminalShape

/-! The physical mask witnesses and costs of the first archived degree-five label. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

noncomputable def archivedFiveLowMask (G : SimpleGraph (Fin n))
    (e : Fin 14 ↪ Fin n) (l : Fin n) : Finset (Fin 14) :=
  highLabels e (bareHighMask G (univ.map e) l)

private theorem archivedFiveLowMask_map (l : Fin n) :
    (archivedFiveLowMask G e l).map e = bareHighMask G (univ.map e) l := by
  unfold archivedFiveLowMask
  rw [highLabels_map, inter_eq_left.mpr (fun _ hz => (mem_bareHighMask.mp hz).1)]

private theorem archivedFiveLowMask_mem {l : Fin n} {i : Fin 14} :
    i ∈ archivedFiveLowMask G e l ↔ Bare G l (e i) := by
  rw [archivedFiveLowMask, mem_highLabels, mem_bareHighMask]
  exact ⟨And.right, fun h => ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩, h⟩⟩

noncomputable def archivedFiveOmittedCost (G : SimpleGraph (Fin n))
    (K : Finset (Fin n)) (l : Fin n) : Nat := by
  classical
  exact if l ∈ K then 0 else bareContacts G K l - 2

noncomputable def archivedFiveRetainedCost (G : SimpleGraph (Fin n))
    (e : Fin 14 ↪ Fin n) (K : Finset (Fin n)) (l : Fin n) : Nat := by
  classical
  exact if l ∈ K then bareContacts G ((univ.map e \ K).erase (e 10)) l else 0

/-- The exact common-low pools and two physical budgets used by the archive. -/
structure ArchivedFiveLowLedger (G : SimpleGraph (Fin n))
    (e : Fin 14 ↪ Fin n) (K : Finset (Fin n)) : Prop where
  pool : ∀ a ∈ zeroMarkH5ArchivePartners, ∃ l ∉ univ.map e,
    archivedFiveLowMask G e l = {a, 10} ∨
      archivedFiveLowMask G e l = ({a, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra a
  discardCap : (((bareNeighborhood G (e 10)) \ K) \ univ.map e).card ≤ 2
  hit : ∀ l ∉ univ.map e, (10 : Fin 14) ∈ archivedFiveLowMask G e l →
    (zeroMarkH5ArchiveS ∩ archivedFiveLowMask G e l).Nonempty →
    l ∈ ((bareNeighborhood G (e 10)) \ K) \ univ.map e
  heavy : ∀ l, 3 ≤ (zeroMarkH5ArchiveS ∩ archivedFiveLowMask G e l).card →
    1 ≤ archivedFiveOmittedCost G K l
  retained : ∀ l ∉ univ.map e, (10 : Fin 14) ∈ archivedFiveLowMask G e l →
    Disjoint zeroMarkH5ArchiveS (archivedFiveLowMask G e l) →
    (∃ j ∈ archivedFiveLowMask G e l, j ∉ zeroMarkH5ArchiveS ∧ j ≠ 10) →
    1 ≤ archivedFiveRetainedCost G e K l
  costCap : (∑ l ∈ univ \ univ.map e, archivedFiveOmittedCost G K l) +
    (∑ l ∈ univ \ univ.map e, archivedFiveRetainedCost G e K l) ≤ 1

private theorem archivedFive_bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, h1, h2⟩ => h.2 ⟨z, h2, h1⟩⟩

/-- Construct the ledger from actual terminals and their bare low masks. -/
theorem zero_mark_h5_archive_low_ledger (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) :
    ∃ K, ArchivedFiveLowLedger G e K := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let I := bareNeighborhood G (e 10)
  have hGood := zero_mark_h5_archive_low_good h
  obtain ⟨K5, hInd5, hLocal5, hChain5, hSupport5, _⟩ := zero_mark_h5_archive_source5_terminal h hGood
  obtain ⟨K, hInd, hLocal, hChain, hSupport, hGain⟩ := zero_mark_h5_archive_source10_terminal h hGood
  let U := (H \ K).erase (e 10)
  have hZero5 := zero_mark_h5_archive_source5_zero_excess h hInd5 hLocal5 hChain5 hSupport5
  obtain ⟨_, hBud⟩ := zero_mark_h5_archive_source10_low_budget h hInd hLocal hChain hSupport
  have hTerminal : zeroMarkH5ArchiveS.map e = K ∩ H := by
    rw [← hSupport, highLabels_map]
  have hOld (l : Fin n) (h10 : (10 : Fin 14) ∈ archivedFiveLowMask G e l) : l ∈ I := by
    simpa [I, bareNeighborhood] using (archivedFive_bare_reverse (archivedFiveLowMask_mem.mp h10))
  have hMapIntersection (l : Fin n) :
      (zeroMarkH5ArchiveS ∩ archivedFiveLowMask G e l).map e =
        (K ∩ H) ∩ bareHighMask G H l := by
    rw [Finset.map_inter, hTerminal, archivedFiveLowMask_map]
  have hKeepNew := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  have hFull : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * 2 := by
    rw [sdiff_eq_empty_iff_subset.mpr hKeepNew.1, card_empty, Nat.add_zero]
    exact hGain
  obtain ⟨pair, hPair⟩ := ordinary_saturated_high_gain_mask_pairing hChain hFull hGood
  have hOneGood (l : Fin n) (hl : l ∈ (I \ K) \ H) : (pair l ∩ H).Nonempty := by
    obtain ⟨hCard, hNew, _⟩ := hPair.pairs l (mem_sdiff.mp hl).1
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (pair l).card by omega)
    exact ⟨z, mem_inter.mpr ⟨hz, hKeepNew.2.2 (hNew hz)⟩⟩
  refine ⟨K, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨l, hl, h10, haBare⟩ := zero_mark_h5_archive_compulsory_low h a ha
    refine ⟨l, hl, ?_⟩
    obtain hMask | hMask := zero_mark_h5_archive_compulsory_low_pool h hInd5 hInd hSupport5 hSupport
      hZero5 hChain hGain ha hl haBare h10
    · exact Or.inl (map_injective e ((archivedFiveLowMask_map l).trans hMask))
    · exact Or.inr (map_injective e ((archivedFiveLowMask_map l).trans hMask))
  · exact (card_le_card sdiff_subset).trans (enlargement_chain_bounds hChain.toEnlargementChain).2.1
  · intro l hl h10 hHit
    apply old_low_discarded_of_mask_hit (I := I) (H := H) hInd (mem_sdiff.mpr ⟨hOld l h10, hl⟩)
    rw [← hMapIntersection]
    exact hHit.map
  · intro l hHeavy
    have hCard : 3 ≤ ((K ∩ H) ∩ bareHighMask G H l).card := by
      rw [← hMapIntersection, card_map]
      exact hHeavy
    have hl : l ∉ K := by
      intro hlK
      have hEmpty := disjoint_iff_inter_eq_empty.mp (chosen_high_disjoint_bareHighMask (H := H) hInd hlK)
      rw [hEmpty, card_empty] at hCard
      omega
    have hc := bareContacts_high_eq_mask_inter_card (G := G) (H := H)
      (S := K ∩ H) inter_subset_right l
    have hMonotone : bareContacts G (K ∩ H) l ≤ bareContacts G K l :=
      card_le_card (filter_subset_filter (Bare G l) inter_subset_left)
    simp only [archivedFiveOmittedCost, if_neg hl]
    omega
  · intro l hl h10 hDisjoint hOther
    have hDisjoint' : Disjoint (K ∩ H) (bareHighMask G H l) := by
      rw [← hTerminal, ← archivedFiveLowMask_map l]
      exact (disjoint_map e).mpr hDisjoint
    have hlK := (hPair.old_low_retained_iff_unhit hInd hOneGood (mem_sdiff.mpr ⟨hOld l h10, hl⟩)).mpr hDisjoint'
    obtain ⟨j, hjMask, hjS, hj10⟩ := hOther
    have hjK : e j ∉ K := by
      intro hK
      have hLabel := (mem_highLabels e K j).mpr hK
      exact hjS (hSupport ▸ hLabel)
    have hjU : e j ∈ U := mem_erase.mpr ⟨fun he => hj10 (e.injective he),
      mem_sdiff.mpr ⟨mem_map.mpr ⟨j, mem_univ _, rfl⟩, hjK⟩⟩
    change 1 ≤ if l ∈ K then bareContacts G U l else 0
    rw [if_pos hlK]
    exact card_pos.mpr ⟨e j, mem_filter.mpr ⟨hjU, archivedFiveLowMask_mem.mp hjMask⟩⟩
  · have hOmitted : (∑ l ∈ univ \ H, archivedFiveOmittedCost G K l) =
        ∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2) := by
      rw [sdiff_eq_filter (univ \ H) K, sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases hl : l ∈ K <;> simp [archivedFiveOmittedCost, hl]
    have hRetained : (∑ l ∈ univ \ H, archivedFiveRetainedCost G e K l) =
        ∑ l ∈ K \ H, bareContacts G U l := by
      have hFilter : (univ \ H).filter (fun l => l ∈ K) = K \ H := by ext l; simp [and_comm]
      rw [← hFilter, sum_filter]
      rfl
    change (∑ l ∈ univ \ H, archivedFiveOmittedCost G K l) +
      (∑ l ∈ univ \ H, archivedFiveRetainedCost G e K l) ≤ 1
    rw [hOmitted, hRetained]
    exact hBud

end Erdos151.Order67
