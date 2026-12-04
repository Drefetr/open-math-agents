import Order67ZeroMarkDegreeFiveArchiveFacts
import Order67SaturatedTerminalLowWitnesses

/-! Ambient excess budgets of the two forced archived terminal supports. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem archived_degree_sum_bound {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    (K : Finset (Fin n)) : (∑ z ∈ K, bareDegree G z) ≤
      5 * (K.card - (highLabels e K).card) + ∑ i ∈ highLabels e K, L.grade i := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  have hMap := highLabels_map e K
  have hSize := card_inter_add_card_sdiff K H
  rw [← hMap, card_map] at hSize
  have hKLow : (K \ H).card = K.card - (highLabels e K).card := by omega
  have hLow : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
    calc
      _ ≤ ∑ _z ∈ K \ H, (5 : Nat) := sum_le_sum fun z hz => h.lowDegree z (mem_sdiff.mp hz).2
      _ = _ := by simp [Nat.mul_comm]
  have hSum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left, ← hMap, sum_map] at hSum
  simp only [h.labelGrade] at hSum
  omega

private theorem archived_center_geometry {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} {m : Nat} {K : Finset (Fin n)} (hNine : L.grade x = 9) (hm : m ≤ 3)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m) :
    K.card = 9 + m ∧ e x ∉ K ∧ 9 - m ≤ bareContacts G K (e x) := by
  classical
  let I := bareNeighborhood G (e x)
  have hI : I.card = 9 := (h.labelGrade x).trans hNine
  obtain ⟨hCard, hLoss, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  change K.card = I.card + m at hCard
  change (I \ K).card ≤ m at hLoss
  have hSplit := card_sdiff_add_card_inter I K
  have hSub : I ∩ K ⊆ K.filter (Bare G (e x)) := fun z hz =>
    mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
  have hContact := card_le_card hSub
  change (I ∩ K).card ≤ bareContacts G K (e x) at hContact
  have hCenter : 9 - m ≤ bareContacts G K (e x) := by omega
  refine ⟨by omega, ?_, hCenter⟩
  intro hx
  have hPos : 0 < bareContacts G K (e x) := by omega
  obtain ⟨z, hz⟩ := card_pos.mp hPos
  obtain ⟨hzK, hBare⟩ := mem_filter.mp hz
  exact hInd hx hzK hBare.1.ne hBare.1

private theorem archived_projected_excess {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    (x : Fin 14) (K : Finset (Fin n)) :
    (∑ z ∈ (univ.map e \ K).erase (e x), (bareContacts G (K ∩ univ.map e) z - 2)) =
      L.excess x (highLabels e K) := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  have hMap := highLabels_map e K
  have hSet : H \ (K ∩ H) = H \ K := by ext z; simp
  have hOutside : ((univ \ S).erase x).map e = (H \ K).erase (e x) := by
    rw [map_erase, Finset.map_sdiff, hMap, hSet]
  rw [← hOutside, sum_map]
  unfold DegreeSixLabel.excess
  apply sum_congr rfl
  intro j _
  rw [← hMap, bareContacts_map_high_labels e L.neighbors h.bare S j]
  simp [DegreeSixLabel.crossings, S, inter_comm]

/-- The raw degree budget bounds omitted-low excess and retained contacts
after the center and the projected high excess are paid. -/
theorem degreeSix_terminal_low_charges {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {x : Fin 14} {m : Nat} {K : Finset (Fin n)} (hNine : L.grade x = 9) (hm : m ≤ 3)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m) :
    let H := (univ : Finset (Fin 14)).map e
    let U := ((H \ K).erase (e x)).filter fun z => 2 ≤ bareContacts G (K ∩ H) z
    let S := highLabels e K
    (∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2)) +
      (∑ l ∈ K \ H, bareContacts G U l) ≤
        (5 * (9 + m - S.card) + ∑ i ∈ S, L.grade i) -
          (degreeSixFloor m + (9 - m - 2) + L.excess x S) := by
  classical
  dsimp only
  obtain ⟨hSize, hxOut, hCenter⟩ := archived_center_geometry h hNine hm hInd hChain
  have hFloor : degreeSixFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := h.floors K hInd hLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hMoves with rfl | rfl | rfl | rfl
    · exact h9 (by omega)
    · exact h10 (by omega)
    · exact h11 (by omega)
    · exact h12 (by omega)
  have hRaw := archived_degree_sum_bound h K
  rw [hSize] at hRaw
  have hProjected := archived_projected_excess h x K
  have hExcess := terminal_excess_with_retained_low_charges
    hInd (mem_map.mpr ⟨x, mem_univ _, rfl⟩ : e x ∈ univ.map e) hxOut
  dsimp only at hExcess
  rw [hProjected] at hExcess
  have hRawEq := bareDegree_sum_eq_effective_add_excess hInd
  omega

/-- The forced XII at source 5 has zero aggregate omitted-low excess. -/
theorem zero_mark_h5_archive_source5_zero_excess
    (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) {K : Finset (Fin n)}
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e 5)) K 3)
    (hSupport : highLabels e K = zeroMarkH5ArchiveT) :
    (∑ z ∈ (univ \ univ.map e) \ K, (bareContacts G K z - 2)) = 0 := by
  obtain ⟨hSize, hOut, hCenter⟩ := archived_center_geometry h (by decide) (by decide) hInd hChain
  have hK : K.card = 12 := by omega
  have hRaw := archived_degree_sum_bound h K
  rw [hK, hSupport, zero_mark_h5_archive_support_grades.2.2] at hRaw
  have hRawCap : (∑ z ∈ K, bareDegree G z) ≤ 92 := by
    have hWidth : zeroMarkH5ArchiveT.card = 8 := by decide
    omega
  have hProjected := archived_projected_excess h 5 K
  rw [hSupport, zero_mark_h5_archive_high_excess.2.2.1] at hProjected
  have hSpent : 92 ≤ 84 + (bareContacts G K (e 5) - 2) +
      ∑ z ∈ (univ.map e \ K).erase (e 5), (bareContacts G (K ∩ univ.map e) z - 2) := by omega
  exact (terminal_caps_of_spent_high_budget hInd (mem_map.mpr ⟨5, mem_univ _, rfl⟩) hOut
    ((h.floors K hInd hLocal).2.2.2 hK) hRawCap hSpent).1

/-- The forced XI at source 10 leaves only one unit shared by omitted-low
excess and retained-low contacts to the saturated omitted highs. -/
theorem zero_mark_h5_archive_source10_low_budget
    (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) {K : Finset (Fin n)}
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e 10)) K 2)
    (hSupport : highLabels e K = zeroMarkH5ArchiveS) :
    let H := (univ : Finset (Fin 14)).map e
    let U := (H \ K).erase (e 10)
    (∀ z ∈ U, bareContacts G (K ∩ H) z = 2) ∧
      (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) +
        (∑ l ∈ K \ H, bareContacts G U l) ≤ 1 := by
  classical
  dsimp only
  let H := (univ : Finset (Fin 14)).map e
  let U := (H \ K).erase (e 10)
  obtain ⟨hSize, hOut, hCenter⟩ := archived_center_geometry h (by decide) (by decide) hInd hChain
  have hK : K.card = 11 := by omega
  have hRaw := archived_degree_sum_bound h K
  rw [hK, hSupport, zero_mark_h5_archive_support_grades.1] at hRaw
  have hRawCap : (∑ z ∈ K, bareDegree G z) ≤ 80 := by
    have hWidth : zeroMarkH5ArchiveS.card = 6 := by decide
    omega
  have hMap := highLabels_map e K
  have hAll (z : Fin n) (hz : z ∈ U) : bareContacts G (K ∩ H) z = 2 := by
    have hzH := (mem_sdiff.mp (mem_of_mem_erase hz)).1
    obtain ⟨i, _, rfl⟩ := mem_map.mp hzH
    have hi : i ∈ (univ \ zeroMarkH5ArchiveS).erase 10 := by
      refine mem_erase.mpr ⟨fun he => (mem_erase.mp hz).1 (congrArg e he), ?_⟩
      refine mem_sdiff.mpr ⟨mem_univ _, fun hS => ?_⟩
      have hiK : i ∈ highLabels e K := by rwa [hSupport]
      exact (mem_sdiff.mp (mem_of_mem_erase hz)).2 ((mem_highLabels e K i).mp hiK)
    rw [← hMap, hSupport, bareContacts_map_high_labels e zeroMarkH5ArchiveLabel.neighbors h.bare]
    simpa [DegreeSixLabel.crossings, inter_comm] using zero_mark_h5_archive_source10_crossings i hi
  have hSat : U.filter (fun z => 2 ≤ bareContacts G (K ∩ H) z) = U :=
    filter_true_of_mem fun z hz => (hAll z hz).ge
  have hExcess := terminal_excess_with_retained_low_charges (H := H)
    hInd (mem_map.mpr ⟨10, mem_univ _, rfl⟩) hOut
  change (bareContacts G K (e 10) - 2) + (∑ z ∈ U, (bareContacts G (K ∩ H) z - 2)) +
    (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) +
    (∑ l ∈ K \ H, bareContacts G (U.filter fun z => 2 ≤ bareContacts G (K ∩ H) z) l) ≤ _ at hExcess
  rw [hSat] at hExcess
  have hRawEq := bareDegree_sum_eq_effective_add_excess hInd
  have hFloor := (h.floors K hInd hLocal).2.2.1 hK
  refine ⟨hAll, ?_⟩
  change (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) +
    (∑ l ∈ K \ H, bareContacts G U l) ≤ 1
  omega

end Erdos151.Order67
