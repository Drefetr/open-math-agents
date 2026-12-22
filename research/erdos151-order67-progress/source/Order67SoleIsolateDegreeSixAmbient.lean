import Order67HighLabelProjection
import Order67SoleIsolateDegreeSixRows
import Order67SoleIsolateDegreeSixAppend
import Order67SoleIsolateDomination
import Order67IsolatedLargeHighLowGood
import Order67DiscardedLowPairs

/-! Ordinary terminals and physical low witnesses for a labeled degree-six case. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

structure DegreeSixAmbient
    (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) (L : DegreeSixLabel) : Prop where
  bare : ∀ i j, j ∈ L.neighbors i ↔ Bare G (e i) (e j)
  spokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = L.spokes i
  lowDegree : ∀ z ∉ univ.map e, bareDegree G z ≤ 5
  maxIndependent : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12
  floors : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
    let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
    (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)

private theorem DegreeSixAmbient.grade {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (i : Fin 14) :
    bareDegree G (e i) = L.grade i := by
  classical
  have hHigh := bareContacts_map_high_labels e L.neighbors h.bare univ i
  have hSplit := bareContacts_partition (G := G) (I := univ) (H := univ.map e) (e i)
  have hPart : bareContacts G (univ \ univ.map e) (e i) +
      bareContacts G (univ.map e) (e i) = bareDegree G (e i) := by
    simpa [bareDegree, bareContacts] using hSplit
  rw [h.spokes, hHigh, univ_inter] at hPart
  simpa [DegreeSixLabel.grade, Nat.add_comm] using hPart.symm

theorem DegreeSixAmbient.old {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (i j : Fin 14) :
    e j ∈ bareNeighborhood G (e i) ↔ j ∈ L.neighbors i := by
  classical
  simp [bareNeighborhood, h.bare]

theorem DegreeSixAmbient.oldHigh {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (i : Fin 14) :
    (bareNeighborhood G (e i) ∩ univ.map e).card = (L.neighbors i).card := by
  classical
  have hLabels : highLabels e (bareNeighborhood G (e i)) = L.neighbors i := by
    ext j
    rw [mem_highLabels, h.old]
  rw [← highLabels_map, hLabels, card_map]

theorem degreeSix_exists_terminal {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (x : Fin 14)
    (hNine : L.grade x = 9) (hTwo : (L.neighbors x).card = 2)
    (hSpokes : ∀ i, L.spokes i ≤ 8) :
    ∃ (K : Finset (Fin n)) (m : Nat), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K m ∧
      DegreeSixRowCandidate L x m (highLabels e K) := by
  classical
  let I := bareNeighborhood G (e x)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e x) z := by simp [I, bareNeighborhood]
  have hI : I.card = 9 := (h.grade x).trans hNine
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hIndI
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hMax := h.maxIndependent K hInd
  have hm : m ≤ 3 := by omega
  have hFloor : degreeSixFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := h.floors K hInd hLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hMoves with rfl | rfl | rfl | rfl
    · exact h9 (by omega)
    · exact h10 (by omega)
    · exact h11 (by omega)
    · exact h12 (by omega)
  obtain ⟨_, hOmit, hIndS, hRetains, hWidth, hRaw, hMarked⟩ :=
    labelled_high_terminal_budgets e L.neighbors L.grade L.spokes h.bare h.grade h.spokes
      (by omega : m < I.card) hOld hInd hChain h.lowDegree hSpokes hFloor
  refine ⟨K, m, hInd, hLocal, hChain, ⟨hm, hOmit, hIndS, ?_, hWidth, ?_, ?_⟩⟩
  · simpa only [hTwo, DegreeSixLabel.crossings] using hRetains
  · simpa only [hI, DegreeSixLabel.excess, DegreeSixLabel.crossings, inter_comm] using hRaw
  · simpa only [hI, DegreeSixLabel.shortage, DegreeSixLabel.crossings, inter_comm] using hMarked

theorem degreeSix_exact_terminal {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) {x : Fin 14} {K : Finset (Fin n)}
    (hNine : L.grade x = 9)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) K 2)
    (hWidth : (highLabels e K).card = 6)
    (hSum : (∑ z ∈ highLabels e K, L.grade z) = 54) :
    e x ∉ K ∧ (∀ y ∉ K, y ≠ e x → bareContacts G K y ≤ 2) ∧
      (∑ z ∈ (univ \ univ.map e) \ K, (bareContacts G K z - 2)) = 0 := by
  classical
  let I := bareNeighborhood G (e x)
  let H := (univ : Finset (Fin 14)).map e
  have hI : I.card = 9 := (h.grade x).trans hNine
  obtain ⟨hKCard, hLoss, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  have hK : K.card = 11 := by
    change K.card = I.card + 2 at hKCard
    omega
  have hCenter : 7 ≤ bareContacts G K (e x) := by
    have hSplit := card_sdiff_add_card_inter I K
    change (I \ K).card ≤ 2 at hLoss
    have hCopy : I ∩ K ⊆ K.filter (Bare G (e x)) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
    have hCard := card_le_card hCopy
    change (I ∩ K).card ≤ bareContacts G K (e x) at hCard
    omega
  have hxOut : e x ∉ K := by
    intro hx
    have hPos : 0 < bareContacts G K (e x) := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    obtain ⟨hzK, hEdge⟩ := mem_filter.mp hz
    exact hInd hx hzK hEdge.1.ne hEdge.1
  have hHX : e x ∈ H := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hFloor := (h.floors K hInd hLocal).2.2.1 hK
  have hSelected : (highLabels e K).map e = K ∩ H := highLabels_map e K
  have hHigh : (K ∩ H).card = 6 := by
    simpa only [← hSelected, card_map] using hWidth
  have hLow : (K \ H).card = 5 := by
    have hCard := card_inter_add_card_sdiff K H
    omega
  have hLowSum : (∑ z ∈ K \ H, bareDegree G z) ≤ 25 := by
    calc
      _ ≤ ∑ _z ∈ K \ H, (5 : Nat) := sum_le_sum fun z hz => h.lowDegree z (mem_sdiff.mp hz).2
      _ = _ := by simp [hLow]
  have hGrade : (∑ z ∈ K ∩ H, bareDegree G z) = 54 := by
    rw [← hSelected, sum_map]
    simpa only [h.grade] using hSum
  have hRaw := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  have hxOmit : e x ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hxOut⟩
  have hAll := bareDegree_sum_eq_effective_add_excess hInd
  have hSplit := sum_erase_add (univ \ K) (fun y => bareContacts G K y - 2) hxOmit
  have hZero : (∑ y ∈ (univ \ K).erase (e x), (bareContacts G K y - 2)) = 0 := by omega
  refine ⟨hxOut, ?_, ?_⟩
  · intro y hyK hyNe
    have hy : y ∈ (univ \ K).erase (e x) :=
      mem_erase.mpr ⟨hyNe, mem_sdiff.mpr ⟨mem_univ _, hyK⟩⟩
    have hOne := single_le_sum (f := fun z => bareContacts G K z - 2)
      (fun _ _ => Nat.zero_le _) hy
    omega
  · apply Nat.eq_zero_of_le_zero
    rw [← hZero]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro z hz
    obtain ⟨hzL, hzK⟩ := mem_sdiff.mp hz
    exact mem_erase.mpr ⟨fun hzX => (mem_sdiff.mp hzL).2 (hzX.symm ▸ hHX),
      mem_sdiff.mpr ⟨mem_univ _, hzK⟩⟩

private theorem DegreeSixAmbient.highBounds {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i)) :
    ∀ z ∈ univ.map e, bareDegree G z ≤ 10 ∧ bareContacts G (univ \ univ.map e) z ≤ 8 ∧
      bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ univ.map e) z) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_map.mp hz
  rw [h.grade, h.spokes]
  exact hCaps i

theorem DegreeSixAmbient.nineLowGood {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    (x : Fin 14) (hNine : L.grade x = 9) (hWidth : (L.neighbors x).card ≤ 3) :
    ∀ z ∉ univ.map e, G.Adj (e x) z → Bare G (e x) z := by
  classical
  have hBound := h.highBounds hCaps
  have hx : e x ∈ univ.map e := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hSize : (bareNeighborhood G (e x)).card = 9 := (h.grade x).trans hNine
  exact isolated_large_high_low_good (by simp) hx
    (Or.inl ⟨hSize, (h.oldHigh x).trans_le hWidth⟩)
    (fun z => by simp [bareNeighborhood])
    (fun z hz => (hBound z hz).1) h.lowDegree
    (fun z hz => (hBound z hz).2.1) (fun z hz => (hBound z hz).2.2)
    h.maxIndependent (fun K hInd hLocal => (h.floors K hInd hLocal).2)

theorem DegreeSixAmbient.noAppendR {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    (x y : Fin 14) (hNine : L.grade x = 9) (hWidth : (L.neighbors x).card ≤ 2)
    (hy : y ∉ L.neighbors x) :
    ¬ G.IsIndepSet (insert (e y) (bareNeighborhood G (e x)) : Finset (Fin n)) := by
  classical
  have hBound := h.highBounds hCaps
  have hx : e x ∈ univ.map e := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hSize : (bareNeighborhood G (e x)).card = 9 := (h.grade x).trans hNine
  exact isolated_spoke_center_no_append (by simp) hx (fun hz => hy ((h.old x y).mp hz))
    (Or.inl ⟨hSize, (h.oldHigh x).trans_le hWidth⟩)
    (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => (hBound z hz).1) h.lowDegree
    (fun z hz => (hBound z hz).2.1) (fun z hz => (hBound z hz).2.2)
    h.maxIndependent (fun K hInd hLocal => (h.floors K hInd hLocal).2)

private theorem DegreeSixAmbient.pureR {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    (x : Fin 14) (hNine : L.grade x = 9) (hWidth : (L.neighbors x).card ≤ 2) :
    ∀ y, G.Adj (e x) y → Bare G (e x) y := by
  classical
  have hBound := h.highBounds hCaps
  have hx : e x ∈ univ.map e := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hSize : (bareNeighborhood G (e x)).card = 9 := (h.grade x).trans hNine
  exact isolated_spoke_center_pure (by simp) hx
    (Or.inl ⟨hSize, (h.oldHigh x).trans_le hWidth⟩)
    (fun z => by simp [bareNeighborhood])
    (fun z hz => (hBound z hz).1) h.lowDegree
    (fun z hz => (hBound z hz).2.1) (fun z hz => (hBound z hz).2.2)
    h.maxIndependent (fun K hInd hLocal => (h.floors K hInd hLocal).2)

/-- The first degree-six label is impossible in the ambient graph.
Both exact XI supports are obtained from ordinary local terminals. -/
theorem sole_isolate_degree_six_first_excluded (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ degreeSixFirst.neighbors i ↔ Bare G (e i) (e j))
    (hSpokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = degreeSixFirst.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) : False := by
  classical
  have h : DegreeSixAmbient G e degreeSixFirst := ⟨hBare, hSpokes, hLow, hMax, hFloors⟩
  have hCaps : ∀ i, degreeSixFirst.grade i ≤ 10 ∧ degreeSixFirst.spokes i ≤ 8 ∧
      degreeSixFirst.grade i ≤ 8 + (8 - degreeSixFirst.spokes i) := by decide
  obtain ⟨K, mK, hK, hLocalK, hChainK, hRowK⟩ :=
    degreeSix_exists_terminal h 8 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨R, mR, hR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 10 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨rfl, hLabelsK⟩ := degreeSixFirst_row8 hRowK
  obtain ⟨rfl, hLabelsR⟩ := degreeSixFirst_row10 hRowR
  obtain ⟨hxOut, hCap, _⟩ := degreeSix_exact_terminal h (x := 8) (by decide) hK hLocalK hChainK
    (by rw [hLabelsK]; decide) (by rw [hLabelsK]; decide)
  obtain ⟨_, _, hZeroR⟩ := degreeSix_exact_terminal h (x := 10) (by decide) hR hLocalR hChainR
    (by rw [hLabelsR]; decide) (by rw [hLabelsR]; decide)
  have hInK (i : Fin 14) (hi : i ∈ ({2, 3, 6, 7, 10, 11} : Finset (Fin 14))) : e i ∈ K :=
    (mem_highLabels e K i).mp (hLabelsK.symm ▸ hi)
  have hInR (i : Fin 14) (hi : i ∈ ({4, 5, 6, 7, 8, 9} : Finset (Fin 14))) : e i ∈ R :=
    (mem_highLabels e R i).mp (hLabelsR.symm ▸ hi)
  have hNotInK : e 0 ∉ K := by
    intro hmem
    have hi := (mem_highLabels e K 0).mpr hmem
    rw [hLabelsK] at hi
    exact (by decide : (0 : Fin 14) ∉ ({2, 3, 6, 7, 10, 11} : Finset (Fin 14))) hi
  have hGain : (K ∩ univ.map e).card = (bareNeighborhood G (e 8) ∩ univ.map e).card + 4 := by
    rw [← highLabels_map, h.oldHigh, card_map, hLabelsK]
    decide
  have hMiss (z : Fin n) (hz : z ∈ bareNeighborhood G (e 8) ∩ univ.map e) :
      ¬ G.Adj (e 0) z := by
    obtain ⟨hzI, hzHigh⟩ := mem_inter.mp hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp hzHigh
    have hCommon := (by decide : ∀ j ∈ degreeSixFirst.neighbors 8, j ∈ degreeSixFirst.neighbors 12)
      j ((h.old 8 j).mp hzI)
    exact ordinary_nonadjacent_of_common_bare_neighbor
      ((hBare 12 0).mp (by decide)) ((hBare 12 j).mp hCommon)
  have hNew6 : e 6 ∈ K \ bareNeighborhood G (e 8) :=
    mem_sdiff.mpr ⟨hInK 6 (by decide), fun hz => (by decide : (6 : Fin 14) ∉ degreeSixFirst.neighbors 8)
      ((h.old 8 6).mp hz)⟩
  have hNew7 : e 7 ∈ K \ bareNeighborhood G (e 8) :=
    mem_sdiff.mpr ⟨hInK 7 (by decide), fun hz => (by decide : (7 : Fin 14) ∉ degreeSixFirst.neighbors 8)
      ((h.old 8 7).mp hz)⟩
  have hExcess := ordinary_terminal_forced_discard_pair_low_excess_of_no_append
    hChainK hGain (fun z hz => (mem_filter.mp hz).2)
    (h.noAppendR hCaps 8 0 (by decide) (by decide) (by decide))
    (h.nineLowGood hCaps 0 (by decide) (by decide)) hMiss hNew6 hNew7
    (e.injective.ne (by decide)) ((hBare 0 6).mp (by decide)) ((hBare 0 7).mp (by decide))
    (hCap (e 0) hNotInK (e.injective.ne (by decide)))
    (h.nineLowGood hCaps 6 (by decide) (by decide)) (h.nineLowGood hCaps 7 (by decide) (by decide))
    hxOut hR (hInR 8 (by decide)) (hInR 6 (by decide)) (hInR 7 (by decide))
  omega

private theorem degreeSixSecond_contradiction (e : Fin 14 ↪ Fin n)
    (h : DegreeSixAmbient G e degreeSixSecond)
    (hGood7 : ∀ l ∉ univ.map e, G.Adj (e 7) l → Bare G (e 7) l)
    (hGood8 : ∀ l ∉ univ.map e, G.Adj (e 8) l → Bare G (e 8) l)
    (hGoodJ : ∀ l ∉ univ.map e, G.Adj (e 13) l → Bare G (e 13) l) : False := by
  classical
  let I := bareNeighborhood G (e 0)
  let H := (univ : Finset (Fin 14)).map e
  have hCaps : ∀ i, degreeSixSecond.grade i ≤ 10 ∧ degreeSixSecond.spokes i ≤ 8 ∧
      degreeSixSecond.grade i ≤ 8 + (8 - degreeSixSecond.spokes i) := by decide
  obtain ⟨K, mK, hK, hLocalK, hChainK, hRowK⟩ :=
    degreeSix_exists_terminal h 0 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨R, mR, hR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 6 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨rfl, hLabelsK⟩ := degreeSixSecond_row0 hRowK
  obtain ⟨rfl, hLabelsR⟩ := degreeSixSecond_row6 hRowR
  obtain ⟨_, hCap, _⟩ := degreeSix_exact_terminal h (x := 0) (by decide) hK hLocalK hChainK
    (by rw [hLabelsK]; decide) (by rw [hLabelsK]; decide)
  obtain ⟨_, _, hZeroR⟩ := degreeSix_exact_terminal h (x := 6) (by decide) hR hLocalR hChainR
    (by rw [hLabelsR]; decide) (by rw [hLabelsR]; decide)
  have hInK (i : Fin 14) (hi : i ∈ ({6, 7, 9, 10, 12, 13} : Finset (Fin 14))) : e i ∈ K :=
    (mem_highLabels e K i).mp (hLabelsK.symm ▸ hi)
  have hInR (i : Fin 14) (hi : i ∈ ({0, 1, 7, 8, 11, 13} : Finset (Fin 14))) : e i ∈ R :=
    (mem_highLabels e R i).mp (hLabelsR.symm ▸ hi)
  have hNotInK : e 8 ∉ K := by
    intro hmem
    have hi := (mem_highLabels e K 8).mpr hmem
    rw [hLabelsK] at hi
    exact (by decide : (8 : Fin 14) ∉ ({6, 7, 9, 10, 12, 13} : Finset (Fin 14))) hi
  have hGain : (K ∩ H).card = (I ∩ H).card + 4 := by
    change (K ∩ univ.map e).card = (bareNeighborhood G (e 0) ∩ univ.map e).card + 4
    rw [← highLabels_map, h.oldHigh, card_map, hLabelsK]
    decide
  have hKeep : I ∩ H ⊆ K := by
    intro z hz
    obtain ⟨hzI, hzHigh⟩ := mem_inter.mp hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp hzHigh
    exact hInK j ((by decide : ∀ i ∈ degreeSixSecond.neighbors 0,
      i ∈ ({6, 7, 9, 10, 12, 13} : Finset (Fin 14))) j ((h.old 0 j).mp hzI))
  have hGainWithLoss : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * 2 := by
    rw [sdiff_eq_empty_iff_subset.mpr hKeep, card_empty, Nat.add_zero]
    exact hGain
  have hNewHigh := (enlargement_chain_of_saturated_high_gain hChainK.toEnlargementChain hGainWithLoss).2.2
  have hEntrants : K \ I ⊆ ({e 9, e 10, e 7, e 13} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp (hNewHigh hz)
    have hj := (mem_highLabels e K j).mpr (mem_sdiff.mp hz).1
    rw [hLabelsK] at hj
    have hjOld : j ∉ degreeSixSecond.neighbors 0 := fun hadj => (mem_sdiff.mp hz).2 ((h.old 0 j).mpr hadj)
    have hjNew := (by decide : ∀ i ∈ ({6, 7, 9, 10, 12, 13} : Finset (Fin 14)),
      i ∉ degreeSixSecond.neighbors 0 → i ∈ ({9, 10, 7, 13} : Finset (Fin 14))) j hj hjOld
    have hjMapped : e j ∈ ({9, 10, 7, 13} : Finset (Fin 14)).map e :=
      mem_map.mpr ⟨j, hjNew, rfl⟩
    simpa only [map_insert, map_singleton] using hjMapped
  have hMiss (z : Fin n) (hz : z ∈ I ∩ H) : ¬ G.Adj (e 8) z := by
    obtain ⟨hzI, hzHigh⟩ := mem_inter.mp hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp hzHigh
    have hj := (h.old 0 j).mp hzI
    have hEither := (by decide : ∀ j ∈ degreeSixSecond.neighbors 0, j = 6 ∨ j = 12) j hj
    rcases hEither with rfl | rfl
    · intro hAdj
      have hPure := h.pureR hCaps 6 (by decide) (by decide) (e 8) hAdj.symm
      exact (by decide : (8 : Fin 14) ∉ degreeSixSecond.neighbors 6) ((h.bare 6 8).mpr hPure)
    · exact ordinary_nonadjacent_of_common_bare_neighbor
        ((h.bare 2 8).mp (by decide)) ((h.bare 2 12).mp (by decide))
  have hNew9 : e 9 ∈ K \ I :=
    mem_sdiff.mpr ⟨hInK 9 (by decide), fun hz => (by decide : (9 : Fin 14) ∉ degreeSixSecond.neighbors 0)
      ((h.old 0 9).mp hz)⟩
  have hNew10 : e 10 ∈ K \ I :=
    mem_sdiff.mpr ⟨hInK 10 (by decide), fun hz => (by decide : (10 : Fin 14) ∉ degreeSixSecond.neighbors 0)
      ((h.old 0 10).mp hz)⟩
  have hExcess := ordinary_terminal_complement_pair_low_excess
    hChainK hGain (fun z hz => (mem_filter.mp hz).2)
    (h.noAppendR hCaps 0 8 (by decide) (by decide) (by decide))
    hGood8 hMiss hNew9 hNew10 (e.injective.ne (by decide))
    ((h.bare 8 9).mp (by decide)) ((h.bare 8 10).mp (by decide))
    (hCap (e 8) hNotInK (e.injective.ne (by decide))) hEntrants
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    hGood7 hGoodJ hR (hInR 0 (by decide)) (hInR 7 (by decide)) (hInR 13 (by decide))
  change (∑ l ∈ (univ \ H) \ R, (bareContacts G R l - 2)) = 0 at hZeroR
  omega

/-- The second degree-six label is impossible in the ambient graph. The
two exceptional low-goodness conditions follow from their append ranks. -/
theorem sole_isolate_degree_six_second_excluded (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ degreeSixSecond.neighbors i ↔ Bare G (e i) (e j))
    (hSpokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = degreeSixSecond.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hLowMax : ∀ K : Finset (Fin n), K ⊆ univ \ univ.map e → G.IsIndepSet K → K.card ≤ 8)
    (hFloors : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) : False := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  have h : DegreeSixAmbient G e degreeSixSecond := ⟨hBare, hSpokes, hLow, hMax, hFloors⟩
  have hCaps : ∀ i, degreeSixSecond.grade i ≤ 10 ∧ degreeSixSecond.spokes i ≤ 8 ∧
      degreeSixSecond.grade i ≤ 8 + (8 - degreeSixSecond.spokes i) := by decide
  have hBound := h.highBounds hCaps
  have hIso : bareContacts G H (e 13) = 0 :=
    (bareContacts_map_high_labels e degreeSixSecond.neighbors hBare univ 13).trans (by decide)
  have hOther (z : Fin n) (hz : z ∈ H) (hne : z ≠ e 13) :
      bareContacts G (univ \ H) z ≤ 7 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    rw [hSpokes]
    exact (by decide : ∀ i : Fin 14, i ≠ 13 → degreeSixSecond.spokes i ≤ 7) i
      (fun hi => hne (congrArg e hi))
  have hTen (z : Fin n) (hz : z ∈ H) (hGrade : bareDegree G z = 10) :
      bareContacts G (univ \ H) z ≤ 6 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    rw [h.grade] at hGrade
    rw [hSpokes]
    exact (by decide : ∀ i : Fin 14, degreeSixSecond.grade i = 10 → degreeSixSecond.spokes i ≤ 6)
      i hGrade
  have hPureJ := sole_isolate_pure_without_ten_seven (H := H) (x := e 13)
    (by simp [H]) (mem_map.mpr ⟨13, mem_univ 13, rfl⟩) ((h.grade 13).trans (by decide))
    hIso hLow (fun z hz => (hBound z hz).1) (fun z hz => (hBound z hz).2.1)
    hOther hTen hMax hLowMax hFloors
  exact degreeSixSecond_contradiction e h
    (degreeSixSecond_lowGood e hBare hSpokes hLow hMax (fun K hInd hK => (hFloors K hInd hK).2) 7 (Or.inl rfl))
    (degreeSixSecond_lowGood e hBare hSpokes hLow hMax (fun K hInd hK => (hFloors K hInd hK).2) 8 (Or.inr rfl))
    (fun z _ hz => hPureJ z hz)

/-- Recover the ambient grade of a labeled high. -/
theorem DegreeSixAmbient.labelGrade {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (i : Fin 14) : bareDegree G (e i) = L.grade i :=
  h.grade i

/-- A seven-spoke grade nine is pure under the isolated-mark grade cap. -/
theorem DegreeSixAmbient.sevenSpokePure {e : Fin 14 ↪ Fin n} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    (i : Fin 14) (hNine : L.grade i = 9) (hWidth : (L.neighbors i).card ≤ 2) :
    ∀ y, G.Adj (e i) y → Bare G (e i) y :=
  h.pureR hCaps i hNine hWidth

end Erdos151.Order67
