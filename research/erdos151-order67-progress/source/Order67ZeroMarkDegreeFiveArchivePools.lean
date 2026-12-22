import Order67ZeroMarkDegreeFiveArchiveFacts
import Order67ZeroMarkDegreeFiveLabel

/-! The four exact common-low pools of the first archived degree-five formula. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

def zeroMarkH5ArchivePartners : Finset (Fin 14) := {0, 1, 2, 4}

def zeroMarkH5ArchiveExtra (a : Fin 14) : Finset (Fin 14) :=
  if a = 0 ∨ a = 1 then {6, 8} else if a = 2 then {5, 8} else {5, 6}

private theorem zero_mark_h5_archive_pool_facts :
    ∀ a ∈ zeroMarkH5ArchivePartners,
      a ≠ 10 ∧ a ∈ zeroMarkH5ArchiveT ∧ (10 : Fin 14) ∈ zeroMarkH5ArchiveT ∧
      Disjoint ({a, 10} : Finset (Fin 14)) zeroMarkH5ArchiveS ∧
      zeroMarkH5ArchiveExtra a ⊆ zeroMarkH5ArchiveS ∧
      (zeroMarkH5ArchiveExtra a).card = 2 ∧
      ∀ j : Fin 14, j ∉ zeroMarkH5ArchiveT →
        j ∉ zeroMarkH5ArchiveLabel.neighbors a → j ∉ zeroMarkH5ArchiveLabel.neighbors 10 →
          j ∈ zeroMarkH5ArchiveExtra a := by
  decide +kernel

/-- The XII at source 5 forbids a third contact in its support. A hit in
the source-10 XI forces both possible extra contacts into the same old
low's mask through its actual discarded-low replacement pair. -/
theorem zero_mark_h5_archive_compulsory_low_pool
    (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) {K5 K10 : Finset (Fin n)}
    (hInd5 : G.IsIndepSet K5) (hInd10 : G.IsIndepSet K10)
    (hSupport5 : highLabels e K5 = zeroMarkH5ArchiveT)
    (hSupport10 : highLabels e K10 = zeroMarkH5ArchiveS)
    (hZero5 : (∑ z ∈ (univ \ univ.map e) \ K5, (bareContacts G K5 z - 2)) = 0)
    (hChain10 : OrdinaryEnlargementChain G (bareNeighborhood G (e 10)) K10 2)
    (hGain10 : (K10 ∩ univ.map e).card =
      (bareNeighborhood G (e 10) ∩ univ.map e).card + 4)
    {a : Fin 14} (ha : a ∈ zeroMarkH5ArchivePartners) {l : Fin n} (hl : l ∉ univ.map e)
    (hBareA : Bare G (e a) l) (hBare10 : Bare G (e 10) l) :
    bareHighMask G (univ.map e) l = ({a, 10} : Finset (Fin 14)).map e ∨
      bareHighMask G (univ.map e) l =
        (({a, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra a).map e := by
  classical
  let I := bareNeighborhood G (e 10)
  let H := (univ : Finset (Fin 14)).map e
  let M := bareHighMask G H l
  let B := ({a, 10} : Finset (Fin 14)).map e
  let E := (zeroMarkH5ArchiveExtra a).map e
  obtain ⟨ha10, haT, h10T, hBS, hES, hECard, hClass⟩ := zero_mark_h5_archive_pool_facts a ha
  have hHigh (i : Fin 14) : e i ∈ H := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hMaskOf (i : Fin 14) (hBare : Bare G (e i) l) : e i ∈ M :=
    mem_bareHighMask.mpr ⟨hHigh i, ⟨hBare.1.symm, fun ⟨v, h1, h2⟩ => hBare.2 ⟨v, h2, h1⟩⟩⟩
  have haM := hMaskOf a hBareA
  have h10M := hMaskOf 10 hBare10
  have hB : B ⊆ M := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact haM
    · exact h10M
  have hNoNeighbor (i j : Fin 14) (hi : e i ∈ M) (hj : e j ∈ M) :
      j ∉ zeroMarkH5ArchiveLabel.neighbors i := by
    intro hEdge
    exact (ordinary_nonadjacent_of_common_bare_neighbor (mem_bareHighMask.mp hi).2
      (mem_bareHighMask.mp hj).2) ((h.bare i j).mp hEdge).1
  have hNoThird (j : Fin 14) (hjM : e j ∈ M) (hja : j ≠ a) (hj10 : j ≠ 10) :
      j ∉ zeroMarkH5ArchiveT := by
    intro hjT
    let X := ({a, 10, j} : Finset (Fin 14)).map e
    refine zero_omitted_low_excess_excludes_three_mask_contacts (T := X)
      hInd5 hZero5 hl ?_ ?_ ?_
    · rw [← highLabels_map e K5, hSupport5]
      apply map_subset_map.mpr
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · change 3 ≤ (({a, 10, j} : Finset (Fin 14)).map e).card
      simp [ha10, Ne.symm hja, Ne.symm hj10]
  have hSubset : M ⊆ B ∪ E := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_bareHighMask.mp hz).1
    by_cases hja : j = a
    · subst j
      exact mem_union_left _ (mem_map.mpr ⟨a, by simp, rfl⟩)
    by_cases hj10 : j = 10
    · subst j
      exact mem_union_left _ (mem_map.mpr ⟨10, by simp, rfl⟩)
    exact mem_union_right _ (mem_map.mpr ⟨j,
      hClass j (hNoThird j hz hja hj10) (hNoNeighbor a j haM hz) (hNoNeighbor 10 j h10M hz), rfl⟩)
  by_cases hExtra : (M ∩ E).Nonempty
  · obtain ⟨z, hz⟩ := hExtra
    have hzM := (mem_inter.mp hz).1
    have hzE := (mem_inter.mp hz).2
    have hEIn : E ⊆ K10 ∩ H := by
      rw [← highLabels_map e K10, hSupport10]
      exact map_subset_map.mpr hES
    have hKeepNew := enlargement_chain_of_full_high_gain hChain10.toEnlargementChain hGain10
    have hFull : (K10 ∩ H).card + ((I ∩ H) \ K10).card = (I ∩ H).card + 2 * 2 := by
      rw [sdiff_eq_empty_iff_subset.mpr hKeepNew.1, card_empty, Nat.add_zero]
      exact hGain10
    obtain ⟨pair, hPair⟩ := ordinary_saturated_high_gain_mask_pairing hChain10 hFull
      (zero_mark_h5_archive_low_good h)
    have hOld : l ∈ I \ H := mem_sdiff.mpr ⟨by simpa [I, bareNeighborhood] using hBare10, hl⟩
    obtain ⟨hDiscard, hMask⟩ := hPair.hit_old_low hInd10 hOld
      ⟨z, mem_inter.mpr ⟨hEIn hzE, hzM⟩⟩
    have hGone := (mem_sdiff.mp hDiscard).1
    obtain ⟨hPairCard, hNew, _⟩ := hPair.pairs l hGone
    have hDisjoint : Disjoint B (K10 ∩ H) := by
      rw [← highLabels_map e K10, hSupport10]
      exact (disjoint_map e).mpr hBS
    have hPairE : pair l ⊆ E := by
      intro w hw
      have hwK := (mem_sdiff.mp (hNew hw)).1
      have hwH := hKeepNew.2.2 (hNew hw)
      have hwMask := hMask (mem_inter.mpr ⟨hw, hwH⟩)
      exact (mem_union.mp (hSubset hwMask)).resolve_left
        (fun hwB => (Finset.disjoint_left.mp hDisjoint) hwB (mem_inter.mpr ⟨hwK, hwH⟩))
    have hEq : pair l = E := eq_of_subset_of_card_le hPairE (by
      change ((zeroMarkH5ArchiveExtra a).map e).card ≤ (pair l).card
      rw [card_map, hECard, hPairCard])
    have hEIntoM : E ⊆ M := by
      intro w hw
      rw [← hEq] at hw
      exact hMask (mem_inter.mpr ⟨hw, hKeepNew.2.2 (hNew hw)⟩)
    right
    rw [map_union]
    exact Subset.antisymm hSubset (union_subset hB hEIntoM)
  · left
    refine Subset.antisymm ?_ hB
    intro w hw
    exact (mem_union.mp (hSubset hw)).resolve_right (fun he => hExtra ⟨w, mem_inter.mpr ⟨hw, he⟩⟩)

end Erdos151.Order67
