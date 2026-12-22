import Order67HighLabelProjection
import Order67SoleIsolateDegreeSixRows
import Order67SoleIsolateDomination

/-! The ambient low-append obstruction for the second sole-isolate degree-six label. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- Project an enlargement chain after appending a low. The append does not
consume any of the subsequent chain's allowance for lost old vertices. -/
theorem degreeSix_lowAppendCandidate_of_chain
    (e : Fin 14 ↪ Fin n) (L : DegreeSixLabel) {x : Fin 14} {y : Fin n}
    {K : Finset (Fin n)} {m : Nat}
    (hBare : ∀ i j, j ∈ L.neighbors i ↔ Bare G (e i) (e j))
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = L.spokes i)
    (hSpokes : ∀ i, L.spokes i ≤ 8)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hNine : 9 ≤ L.grade x)
    (hyH : y ∉ univ.map e) (hyOld : y ∉ bareNeighborhood G (e x))
    (hInd : G.IsIndepSet K) (hMax : K.card ≤ 12)
    (hChain : OrdinaryEnlargementChain G (insert y (bareNeighborhood G (e x))) K m)
    (hFloor : let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack)) :
    DegreeSixLowAppendCandidate L x m (highLabels e K) := by
  let I := bareNeighborhood G (e x)
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  let off := (univ \ S).erase x
  let F := degreeSixFloor (L.grade x + 1 + m - 9)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e x) z := by simp [I, bareNeighborhood]
  have hGrade (i : Fin 14) : bareDegree G (e i) = L.grade i := by
    have hHigh := bareContacts_map_high_labels e L.neighbors hBare univ i
    have hPart : bareContacts G (univ \ H) (e i) + bareContacts G H (e i) =
        bareDegree G (e i) := by
      simpa [bareDegree, bareContacts, H] using
        (bareContacts_partition (G := G) (I := univ) (H := H) (e i))
    change bareContacts G (univ \ univ.map e) (e i) + bareContacts G (univ.map e) (e i) =
      bareDegree G (e i) at hPart
    rw [hSpoke, hHigh, univ_inter] at hPart
    simpa [DegreeSixLabel.grade, Nat.add_comm] using hPart.symm
  have hICard : I.card = L.grade x := hGrade x
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  change K.card = (insert y I).card + m at hSize
  rw [card_insert_of_notMem hyOld, hICard] at hSize
  have hOrder : L.grade x + 1 + m ≤ 12 := hSize ▸ hMax
  have hF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    have hRanks : L.grade x + 1 + m = 10 ∨ L.grade x + 1 + m = 11 ∨
        L.grade x + 1 + m = 12 := by omega
    obtain ⟨h10, h11, h12⟩ := hFloor
    rcases hRanks with h | h | h
    · simpa [F, h, degreeSixFloor] using h10 (hSize.trans h)
    · simpa [F, h, degreeSixFloor] using h11 (hSize.trans h)
    · simpa [F, h, degreeSixFloor] using h12 (hSize.trans h)
  have hMember : e x ∈ H := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hCard : H.card = 14 := by simp [H]
  have hSpokeH (i : Fin 14) : bareContacts G (univ \ H) (e i) = L.spokes i := hSpoke i
  have hSpokeCap (z : Fin n) (hz : z ∈ H) : bareContacts G (univ \ H) z ≤ 8 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact (hSpokeH i).le.trans (hSpokes i)
  have hSelected : S.map e = K ∩ H := highLabels_map e K
  have hSelectedCard : (K ∩ H).card = S.card := by rw [← hSelected, card_map]
  have hOldMap : (L.neighbors x).map e = I ∩ H := by
    have hOldLabels : L.neighbors x = highLabels e I := by
      ext i
      exact (hBare x i).trans ((hOld (e i)).symm.trans (mem_highLabels e I i).symm)
    rw [hOldLabels, highLabels_map]
  have hBoth : (L.neighbors x ∩ S).map e = (I ∩ H) ∩ K := by
    rw [map_inter, hOldMap, hSelected]
    ext i
    simp only [mem_inter]
    tauto
  have hOldHigh : (I ∩ H).card = (L.neighbors x).card := by rw [← hOldMap, card_map]
  have hKeptHigh : ((I ∩ H) ∩ K).card = L.crossings x S := by
    rw [← hBoth, card_map]
    rfl
  have hOutside : off.map e = (H \ K).erase (e x) := by
    have hDiff : H \ (K ∩ H) = H \ K := by
      ext z
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [show off = (univ \ S).erase x by rfl, map_erase, Finset.map_sdiff, hSelected, hDiff]
  have hOldLost (J : Finset (Fin n)) (hJI : J ⊆ I) : (J \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K (hJI.trans (subset_insert y I)))).trans hLost
  have hKeepOld : L.grade x - m ≤ (I ∩ K).card := by
    have hPart := card_sdiff_add_card_inter I K
    have hMissing := hOldLost I (Subset.refl _)
    omega
  have hKeepCenter : (I ∩ K).card ≤ bareContacts G K (e x) :=
    card_le_card fun _ hz => mem_filter.mpr ⟨(mem_inter.mp hz).2, (hOld _).mp (mem_inter.mp hz).1⟩
  have hxOut : e x ∉ K := by
    intro hx
    have hPos : 0 < bareContacts G K (e x) := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    have hEdge := (mem_filter.mp hz).2
    exact hInd hx (mem_filter.mp hz).1 hEdge.1.ne hEdge.1
  have hKeepLow : L.grade x - m - L.crossings x S ≤ bareContacts G (K \ H) (e x) := by
    have hPart := card_inter_add_card_sdiff (I ∩ K) H
    rw [inter_right_comm I K H, hKeptHigh] at hPart
    have hCross : ((I ∩ K) \ H).card ≤ bareContacts G (K \ H) (e x) := by
      apply card_le_card
      intro z hz
      obtain ⟨hzIK, hzH⟩ := mem_sdiff.mp hz
      obtain ⟨hzI, hzK⟩ := mem_inter.mp hzIK
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH⟩, (hOld z).mp hzI⟩
    omega
  have hIndS (i : Fin 14) (hi : i ∈ S) (j : Fin 14) (hj : j ∈ S) : j ∉ L.neighbors i := by
    intro h
    have hEdge := ((hBare i j).mp h).1
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj) hEdge.ne hEdge
  have hOldPart := card_sdiff_add_card_inter (I ∩ H) K
  rw [hKeptHigh, hOldHigh] at hOldPart
  have hMissingHigh := hOldLost (I ∩ H) inter_subset_left
  have hGrow := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  rw [insert_inter_of_notMem hyH] at hGrow
  change (K ∩ H).card + ((I ∩ H) \ K).card ≤ (I ∩ H).card + 2 * m at hGrow
  rw [hSelectedCard, hOldHigh] at hGrow
  have hLowCard : (K \ H).card = L.grade x + 1 + m - S.card := by
    have hPart := card_inter_add_card_sdiff K H
    omega
  have hRaw :
      F + (L.grade x - m - 2) + (∑ z ∈ (H \ K).erase (e x), (bareContacts G (K ∩ H) z - 2)) ≤
        5 * (K \ H).card + ∑ z ∈ K ∩ H, bareDegree G z := by
    have hPacking := terminal_floor_add_excess_le_bare_degree_sum hInd hMember hxOut hF
    have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hCap : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
          (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _ ∈ K \ H, 5)
    omega
  have hMarked :
      F + (L.grade x - m - L.crossings x S) +
        (∑ z ∈ K ∩ H, (8 - bareContacts G (univ \ H) z)) +
        (∑ z ∈ (H \ K).erase (e x), (2 - bareContacts G (K ∩ H) z)) ≤
          5 * K.card + 28 + (K ∩ H).card := by
    have hPacking := bare_selected_spoke_deficit_center_and_shortage_bound
      hInd hCard hMember hxOut hLow hSpokeCap hF
    omega
  refine ⟨hOrder, fun hx => hxOut ((mem_highLabels e K x).mp hx), hIndS, ?_, ?_, ?_, ?_⟩
  · change (L.neighbors x).card ≤ L.crossings x S + m
    omega
  · change S.card ≤ L.crossings x S + 2 * m
    omega
  · rw [hLowCard, ← hOutside, ← hSelected, sum_map, sum_map] at hRaw
    simpa only [F, S, off, Function.Embedding.coeFn_mk, hGrade, DegreeSixLabel.excess,
      DegreeSixLabel.crossings, inter_comm, bareContacts_map_high_labels e L.neighbors hBare] using hRaw
  · rw [hSize, hSelectedCard, ← hOutside, ← hSelected, sum_map, sum_map] at hMarked
    simpa only [F, S, off, Function.Embedding.coeFn_mk, hSpokeH, DegreeSixLabel.shortage,
      DegreeSixLabel.crossings, inter_comm, bareContacts_map_high_labels e L.neighbors hBare] using hMarked

open Classical in
/-- In the second label the vertices 7 and 8 have only bare ordinary low neighbors. -/
theorem degreeSixSecond_lowGood (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ degreeSixSecond.neighbors i ↔ Bare G (e i) (e j))
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = degreeSixSecond.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), G.IsIndepSet K → OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack))
    (x : Fin 14) (hx : x = 7 ∨ x = 8) :
    ∀ y ∉ univ.map e, G.Adj (e x) y → Bare G (e x) y := by
  intro y hyH hyAdj
  by_contra hyBare
  let I := bareNeighborhood G (e x)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e x) z := by simp [I, bareNeighborhood]
  have hyOld : y ∉ I := fun hy => hyBare ((hOld y).mp hy)
  have hAppend : G.IsIndepSet (insert y I : Finset (Fin n)) := by
    intro u hu v hv hne huv
    change u ∈ insert y I at hu
    change v ∈ insert y I at hv
    rcases mem_insert.mp hu with huY | hu
    · subst u
      rcases mem_insert.mp hv with hvY | hv
      · exact hne hvY.symm
      · exact ((hOld v).mp hv).2 ⟨y, hyAdj.symm, huv⟩
    · rcases mem_insert.mp hv with hvY | hv
      · subst v
        exact ((hOld u).mp hu).2 ⟨y, hyAdj.symm, huv.symm⟩
      · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  have hNine : 9 ≤ degreeSixSecond.grade x := by rcases hx with rfl | rfl <;> decide
  have hSpokes : ∀ i, degreeSixSecond.spokes i ≤ 8 := by decide
  have hCandidate := degreeSix_lowAppendCandidate_of_chain e degreeSixSecond
    hBare hSpoke hSpokes hLow hNine hyH hyOld hInd (hMax K hInd) hChain (hFloor K hInd hLocal)
  rcases hx with rfl | rfl
  · exact degreeSixSecond_noLowAppend7 hCandidate
  · exact degreeSixSecond_noLowAppend8 hCandidate

end Erdos151.Order67
