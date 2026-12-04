import Order67ZeroMarkDegreeFiveRows
import Order67ZeroMarkDegreeFiveLabel
import Order67IsolatedLargeHighLowGood

/-! Physical discard pairs in the first zero-mark degree-five label. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem ZeroMarkH5Ambient.old_labels (h : ZeroMarkH5Ambient G e) (i : Fin 14) :
    highLabels e (bareNeighborhood G (e i)) = zeroMarkH5Label.neighbors i := by
  ext j
  exact (mem_highLabels e _ j).trans ((h.old i (e j)).trans (h.bare i j).symm)

/-- Each selected type in the fixed label has bare ordinary edges to lows. -/
theorem ZeroMarkH5Ambient.low_good (h : ZeroMarkH5Ambient G e)
    (v : Fin n) (hv : v ∈ univ.map e) (y : Fin n) (hy : y ∉ univ.map e)
    (hAdj : G.Adj v y) : Bare G v y := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hv
  let I := bareNeighborhood G (e i)
  let H := (univ : Finset (Fin 14)).map e
  have hSize : I.card = 9 ∧ (I ∩ H).card ≤ 3 ∨ I.card = 10 ∧ (I ∩ H).card ≤ 5 := by
    have hCard := congrArg Finset.card (highLabels_map e I)
    rw [card_map, h.old_labels i] at hCard
    change (zeroMarkH5Label.neighbors i).card = (I ∩ H).card at hCard
    have hGrade : I.card = zeroMarkH5Label.grade i := h.grade i
    rw [← hCard, hGrade]
    fin_cases i <;> decide
  have hHigh (z : Fin n) (hz : z ∈ H) : bareDegree G z ≤ 10 := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    rw [h.grade]
    fin_cases j <;> decide
  have hSpokes (z : Fin n) (hz : z ∈ H) : bareContacts G (univ \ H) z ≤ 8 := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    change bareContacts G (univ \ univ.map e) (e j) ≤ 8
    rw [h.spokes]
    fin_cases j <;> decide
  have hDeficit (z : Fin n) (hz : z ∈ H) :
      bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z) := by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hz
    change bareDegree G (e j) ≤ 8 + (8 - bareContacts G (univ \ univ.map e) (e j))
    rw [h.grade, h.spokes]
    fin_cases j <;> decide
  exact isolated_large_high_low_good (by simp [H]) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    hSize (h.old i) hHigh h.lowDegree hSpokes hDeficit h.maxIndependent
    (fun K _ hK => (h.floors K hK).2) y hy hAdj

/-- A local terminal at source 12 has an actual pairing of its discarded
lows. No replacement pair can comprise labels 8 and 10, as source 9 would
then have a low with three contacts despite its checked zero-excess budget. -/
theorem zero_mark_h5_source12_physical_pairs (h : ZeroMarkH5Ambient G e) :
    let I := bareNeighborhood G (e 12)
    let H := (univ : Finset (Fin 14)).map e
    ∃ K : Finset (Fin n), ∃ m : Nat, ∃ pair : Fin n → Finset (Fin n),
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ OrdinaryEnlargementChain G I K m ∧
      ActualLowMaskPairing G I K H H pair ∧
      (∀ l ∈ I \ K, l ∉ H) ∧
      (m, highLabels e K) ∈ h5Source12Rows ∧
      K \ I = ((highLabels e K) \ zeroMarkH5Label.neighbors 12).map e ∧
      (∀ l ∈ I \ K, ¬ (e 8 ∈ pair l ∧ e 10 ∈ pair l)) := by
  classical
  dsimp only
  let I := bareNeighborhood G (e 12)
  let H := (univ : Finset (Fin 14)).map e
  obtain ⟨K, m, hInd, hLocal, hChain, hRows, hRetained, hWidth⟩ := zero_mark_h5_source12_terminal h
  have hGain : (K ∩ H).card = (I ∩ H).card + 2 * m := by
    have hOldCard := congrArg Finset.card (highLabels_map e I)
    have hNewCard := congrArg Finset.card (highLabels_map e K)
    rw [card_map, h.old_labels 12] at hOldCard
    rw [card_map] at hNewCard
    change _ = (I ∩ H).card at hOldCard
    change _ = (K ∩ H).card at hNewCard
    unfold DegreeSixLabel.crossings at hWidth
    rw [inter_eq_left.mpr hRetained, hNewCard, hOldCard] at hWidth
    exact hWidth
  obtain ⟨hKeep, _, hNewHigh⟩ :=
    enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  have hEntrants : K \ I = ((highLabels e K) \ zeroMarkH5Label.neighbors 12).map e := by
    rw [← h.old_labels 12]
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, rfl⟩ := mem_map.mp (hNewHigh hz)
      obtain ⟨hiK, hiI⟩ := mem_sdiff.mp hz
      exact mem_map.mpr ⟨i, mem_sdiff.mpr ⟨(mem_highLabels e K i).mpr hiK,
        fun hi => hiI ((mem_highLabels e I i).mp hi)⟩, rfl⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      obtain ⟨hiK, hiI⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_highLabels e K i).mp hiK,
        fun hi => hiI ((mem_highLabels e I i).mpr hi)⟩
  have hDiscardLow (l : Fin n) (hl : l ∈ I \ K) : l ∉ H := by
    intro hlH
    exact (mem_sdiff.mp hl).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp hl).1, hlH⟩))
  have hSaturated : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m := by
    rw [sdiff_eq_empty_iff_subset.mpr hKeep, card_empty, Nat.add_zero]
    exact hGain
  obtain ⟨pair, hPair⟩ := ordinary_saturated_high_gain_mask_pairing hChain hSaturated h.low_good
  obtain ⟨K9, _, hInd9, _, _, hRows9, hZero9⟩ := zero_mark_h5_source9_terminal h
  have hSelected (j : Fin 14) (hj : j ∈ ({8, 10, 12} : Finset (Fin 14))) : e j ∈ K9 ∩ H := by
    have hLabel : j ∈ highLabels e K9 := by
      simp only [mem_insert, mem_singleton] at hj
      rcases hRows9 with ⟨_, hSupport⟩ | ⟨_, hSupport⟩ <;> rw [hSupport] <;>
        rcases hj with rfl | rfl | rfl <;> decide
    exact mem_inter.mpr ⟨(mem_highLabels e K9 j).mp hLabel, mem_map.mpr ⟨j, mem_univ j, rfl⟩⟩
  refine ⟨K, m, pair, hInd, hLocal, hChain, hPair, hDiscardLow, hRows, hEntrants, ?_⟩
  intro l hl hPairMembers
  exact zero_mark_degree_five_exceptional_pair_conflict hPair hInd9 hZero9
    (mem_inter.mp (hSelected 12 (by decide))).2 (fun z hz => (h.old 12 z).mp hz)
    (mem_sdiff.mpr ⟨hl, hDiscardLow l hl⟩) hPairMembers.1 hPairMembers.2
    (mem_inter.mp (hSelected 8 (by decide))).2
    (mem_inter.mp (hSelected 10 (by decide))).2
    (hSelected 8 (by decide)) (hSelected 10 (by decide)) (hSelected 12 (by decide))
    ⟨fun hEq => (by decide : (12 : Fin 14) ≠ 8) (e.injective hEq),
      fun hEq => (by decide : (12 : Fin 14) ≠ 10) (e.injective hEq),
      fun hEq => (by decide : (8 : Fin 14) ≠ 10) (e.injective hEq)⟩

end Erdos151.Order67
