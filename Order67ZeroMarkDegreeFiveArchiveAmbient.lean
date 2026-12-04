import Order67ZeroMarkDegreeFiveArchiveLedger
import Order67ArchivedFiveMaskModel

/-! From an ambient graph to the exact archived 431-clause formula. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ArchivedFiveMaskModel (decodedMask usedIds hitIds heavyIds presentIds presentIds_mem)

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem archive_present_ids_le_cost (L : Finset (Fin n))
    (mask : Fin n → Finset (Fin 14)) (ids : List Nat) (cost : Fin n → Nat)
    (hUsed : ∀ i ∈ ids, i ∈ usedIds)
    (hCharge : ∀ l ∈ L, ∀ i ∈ ids, mask l = decodedMask i → 1 ≤ cost l) :
    ((ids.toFinset).filter (· ∈ presentIds L mask)).card ≤ ∑ l ∈ L, cost l := by
  classical
  let chosen := ids.toFinset.filter (· ∈ presentIds L mask)
  have hImage : chosen.image decodedMask = ids.toFinset.image decodedMask ∩ L.image mask := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
      obtain ⟨hiId, hiPresent⟩ := mem_filter.mp hi
      obtain ⟨l, hl, hlEq⟩ := (presentIds_mem L mask (hUsed i (List.mem_toFinset.mp hiId))).mp hiPresent
      exact mem_inter.mpr ⟨mem_image_of_mem _ hiId, mem_image.mpr ⟨l, hl, hlEq⟩⟩
    · intro hB
      obtain ⟨hId, hMask⟩ := mem_inter.mp hB
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hId
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
      exact (presentIds_mem L mask (hUsed i (List.mem_toFinset.mp hi))).mpr (mem_image.mp hMask)
  have hNodup : (usedIds.map decodedMask).Nodup :=
    List.pairwise_map.mpr ArchivedFiveMaskModel.decodedMask_codebook_pairwise
  have hCard : (chosen.image decodedMask).card = chosen.card :=
    card_image_of_injOn fun i hi j hj hEq => List.inj_on_of_nodup_map hNodup
      (hUsed i (List.mem_toFinset.mp (mem_filter.mp hi).1))
      (hUsed j (List.mem_toFinset.mp (mem_filter.mp hj).1)) hEq
  change chosen.card ≤ _
  rw [← hCard, hImage]
  simpa using maskPresence_weight_le_physical L mask (ids.toFinset.image decodedMask)
    (fun _ => 1) cost (by
      intro l hl hMask
      obtain ⟨i, hi, hEq⟩ := mem_image.mp hMask
      exact hCharge l hl i (List.mem_toFinset.mp hi) hEq.symm)

private theorem archive_hit_data :
    (∀ i ∈ hitIds, i ∈ usedIds) ∧
    (∀ i ∈ hitIds, (10 : Fin 14) ∈ decodedMask i ∧ (zeroMarkH5ArchiveS ∩ decodedMask i).Nonempty) := by
  decide +kernel

private theorem archive_heavy_data :
    (∀ i ∈ heavyIds, i ∈ usedIds) ∧
    (∀ i ∈ heavyIds, 3 ≤ (zeroMarkH5ArchiveS ∩ decodedMask i).card ∨
      ((10 : Fin 14) ∈ decodedMask i ∧ Disjoint zeroMarkH5ArchiveS (decodedMask i) ∧
        ∃ j ∈ decodedMask i, j ∉ zeroMarkH5ArchiveS ∧ j ≠ 10)) := by
  decide +kernel

private theorem archive_pool_data :
    decodedMask 95 = {0, 10} ∧ decodedMask 98 = ({0, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra 0 ∧
    decodedMask 73 = {1, 10} ∧ decodedMask 76 = ({1, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra 1 ∧
    decodedMask 53 = {2, 10} ∧ decodedMask 56 = ({2, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra 2 ∧
    decodedMask 28 = {4, 10} ∧ decodedMask 34 = ({4, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra 4 := by
  decide +kernel

private theorem archive_hit_cap {K : Finset (Fin n)} (h : ArchivedFiveLowLedger G e K) :
    (hitIds.toFinset.filter (· ∈ presentIds (univ \ univ.map e) (archivedFiveLowMask G e))).card ≤ 2 := by
  classical
  let D := ((bareNeighborhood G (e 10)) \ K) \ univ.map e
  let L := (univ : Finset (Fin n)) \ univ.map e
  let cost (l : Fin n) : Nat := if l ∈ D then 1 else 0
  have hCharge (l : Fin n) (hl : l ∈ L) (i : Nat) (hi : i ∈ hitIds)
      (hm : archivedFiveLowMask G e l = decodedMask i) : 1 ≤ cost l := by
    obtain ⟨hCenter, hContact⟩ := archive_hit_data.2 i hi
    have hD : l ∈ D := h.hit l (mem_sdiff.mp hl).2 (hm.symm ▸ hCenter) (hm.symm ▸ hContact)
    simp [cost, hD]
  have hCount := archive_present_ids_le_cost L (archivedFiveLowMask G e) hitIds cost
    archive_hit_data.1 hCharge
  have hCap : (∑ l ∈ L, cost l) ≤ D.card := by
    change (∑ l ∈ L, if l ∈ D then (1 : Nat) else 0) ≤ D.card
    rw [← sum_filter]
    simpa using card_le_card (s := L.filter (· ∈ D)) (t := D) fun l hl => (mem_filter.mp hl).2
  exact hCount.trans (hCap.trans h.discardCap)

private theorem archive_heavy_cap {K : Finset (Fin n)} (h : ArchivedFiveLowLedger G e K) :
    (heavyIds.toFinset.filter (· ∈ presentIds (univ \ univ.map e) (archivedFiveLowMask G e))).card ≤ 1 := by
  classical
  let L := (univ : Finset (Fin n)) \ univ.map e
  let cost (l : Fin n) := archivedFiveOmittedCost G K l + archivedFiveRetainedCost G e K l
  have hCharge (l : Fin n) (hl : l ∈ L) (i : Nat) (hi : i ∈ heavyIds)
      (hm : archivedFiveLowMask G e l = decodedMask i) : 1 ≤ cost l := by
    rcases archive_heavy_data.2 i hi with hOmitted | ⟨hCenter, hDisjoint, hOther⟩
    · exact (h.heavy l (hm.symm ▸ hOmitted)).trans (Nat.le_add_right _ _)
    · have hRetained := h.retained l (mem_sdiff.mp hl).2 (hm.symm ▸ hCenter)
        (hm.symm ▸ hDisjoint) (hm.symm ▸ hOther)
      exact hRetained.trans (Nat.le_add_left _ _)
  have hCount := archive_present_ids_le_cost L (archivedFiveLowMask G e) heavyIds cost
    archive_heavy_data.1 hCharge
  apply hCount.trans
  have heq : (∑ l ∈ L, cost l) =
      (∑ l ∈ L, archivedFiveOmittedCost G K l) + (∑ l ∈ L, archivedFiveRetainedCost G e K l) :=
    sum_add_distrib
  rw [heq]
  exact h.costCap

private theorem archive_pool_of_codes {K : Finset (Fin n)} (h : ArchivedFiveLowLedger G e K)
    {a : Fin 14} (ha : a ∈ zeroMarkH5ArchivePartners) {i j : Nat}
    (hi : decodedMask i = {a, 10})
    (hj : decodedMask j = ({a, 10} : Finset (Fin 14)) ∪ zeroMarkH5ArchiveExtra a) :
    ∃ l ∈ univ \ univ.map e,
      archivedFiveLowMask G e l = decodedMask i ∨ archivedFiveLowMask G e l = decodedMask j := by
  obtain ⟨l, hl, hMask⟩ := h.pool a ha
  exact ⟨l, mem_sdiff.mpr ⟨mem_univ _, hl⟩, by simpa only [hi, hj] using hMask⟩

/-- An ambient realization of the exact archived label would satisfy the
431-clause archived formula using its physical bare low masks. -/
theorem zero_mark_h5_archive_formula_sat (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) :
    ∃ assignment, ArchivedFiveFormula.formula.Sat assignment := by
  obtain ⟨K, hLedger⟩ := zero_mark_h5_archive_low_ledger h
  obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h4a, h4b⟩ := archive_pool_data
  exact ArchivedFiveMaskModel.actual_mask_formula_sat (univ \ univ.map e) (archivedFiveLowMask G e)
    (archive_pool_of_codes hLedger (by decide) h0a h0b)
    (archive_pool_of_codes hLedger (by decide) h1a h1b)
    (archive_pool_of_codes hLedger (by decide) h2a h2b)
    (archive_pool_of_codes hLedger (by decide) h4a h4b)
    (archive_hit_cap hLedger) (archive_heavy_cap hLedger)

/-- The kernel-checked archive refutes the first numbered degree-five case. -/
theorem zero_mark_h5_archive_label_excluded (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) : False := by
  obtain ⟨assignment, hSat⟩ := zero_mark_h5_archive_formula_sat h
  simp [Std.Sat.CNF.Sat, ArchivedFiveFormula.formula_unsat assignment] at hSat

end Erdos151.Order67
