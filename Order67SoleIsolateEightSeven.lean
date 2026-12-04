import Order67SoleIsolatePAppendGraph

/-! Ordinary contacts from an eight-grade seven-spoke high to the sole
isolate's old lows are bare. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- The sole isolate's bare lows cannot be nonbare ordinary neighbors of
an eight-grade seven-spoke high in the no-D, no-T branch. -/
theorem sole_isolate_eight_seven_bare_at_old_low
    {H : Finset (Fin n)} {x j a : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hj : j ∈ H)
    (hxGrade : bareDegree G x = 8) (hxSpoke : bareContacts G (univ \ H) x = 7)
    (hjGrade : bareDegree G j = 8) (hjIso : bareContacts G H j = 0)
    (haLow : a ∉ H) (haOld : Bare G j a) (hAdj : G.Adj x a)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloor : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) : Bare G x a := by
  by_contra haNonbare
  let I := bareNeighborhood G x
  have hOld (v : Fin n) : v ∈ I ↔ Bare G x v := by simp [I, bareNeighborhood]
  have haI : a ∉ I := fun h => haNonbare ((hOld a).mp h)
  have hI : I.card = 8 := hxGrade
  have hOldHigh : (I ∩ H).card = 1 := by
    have hFilter : I ∩ H = H.filter (Bare G x) := by
      ext v
      simp [hOld, and_comm]
    rw [hFilter]
    change bareContacts G H x = 1
    have hParts := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter, hxSpoke] at hParts
    change 7 + bareContacts G H x = bareDegree G x at hParts
    omega
  have hjSpoke : bareContacts G (univ \ H) j = 8 := by
    have hParts := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter, hjIso, add_zero] at hParts
    exact hParts.trans hjGrade
  have hxj : x ≠ j := by
    intro h
    rw [h, hjSpoke] at hxSpoke
    omega
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 := by
    by_cases h : v = j
    · simp [h, hjSpoke]
    · exact (hNonmark v hv h).trans (by decide)
  have hAppend : G.IsIndepSet (insert a I : Finset (Fin n)) := by
    intro u hu v hv hne huv
    change u ∈ insert a I at hu
    change v ∈ insert a I at hv
    rcases mem_insert.mp hu with he | hu
    · subst u
      rcases mem_insert.mp hv with he | hv
      · exact hne he.symm
      · exact ((hOld v).mp hv).2 ⟨a, hAdj.symm, huv⟩
    · rcases mem_insert.mp hv with he | hv
      · subst v
        exact ((hOld u).mp hu).2 ⟨a, hAdj.symm, huv.symm⟩
      · exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hAppend
  obtain ⟨hKCard, hLostAll, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  rw [card_insert_of_notMem haI, hI] at hKCard
  have hMaxK := hMax K hInd
  have hm : m ≤ 3 := by omega
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  let z : Nat := if j ∈ S then 1 else 0
  let q := (S.filter fun v => bareDegree G v = 10).card
  let g := ∑ v ∈ S, bareDegree G v
  let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
  let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
  let F := if m = 0 then 52 else if m = 1 then 63 else if m = 2 then 74 else 84
  have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := hFloor K hLocal
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hMoves with rfl | rfl | rfl | rfl
    · exact h9 (by omega)
    · exact h10 (by omega)
    · exact h11 (by omega)
    · exact h12 (by omega)
  have hWidth : S.card ≤ 1 + 2 * m := by
    have hCount := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
    rw [insert_inter_of_notMem haLow, hOldHigh] at hCount
    change S.card + _ ≤ _ at hCount
    omega
  have hP : p ≤ 1 := by
    simpa [p, hOldHigh] using
      card_le_card (show (I ∩ H) ∩ K ⊆ I ∩ H from inter_subset_left)
  have hOldLoss : (I \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K (subset_insert a I))).trans hLostAll
  have hKeep := card_sdiff_add_card_inter I K
  have hKL := card_inter_add_card_sdiff (I ∩ K) H
  rw [inter_right_comm I K H] at hKL
  change p + ((I ∩ K) \ H).card = (I ∩ K).card at hKL
  have hOldCross : (I ∩ K).card ≤ bareContacts G K x :=
    card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, (hOld v).mp (mem_inter.mp hv).1⟩
  have hOldLowCross : ((I ∩ K) \ H).card ≤ bareContacts G (K \ H) x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvIK, hvH⟩ := mem_sdiff.mp hv
    obtain ⟨hvI, hvK⟩ := mem_inter.mp hvIK
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvK, hvH⟩, (hOld v).mp hvI⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPos : 0 < bareContacts G K x := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hPos
    obtain ⟨hvK, hvEdge⟩ := mem_filter.mp hv
    exact hInd hxK hvK hvEdge.1.ne hvEdge.1
  have hLowCard := card_inter_add_card_sdiff K H
  change S.card + (K \ H).card = K.card at hLowCard
  have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun v hv => hLow v (mem_sdiff.mp hv).2) :
      (∑ v ∈ K \ H, bareDegree G v) ≤ ∑ _ ∈ K \ H, 5)
  have hSum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  change (∑ v ∈ K \ H, bareDegree G v) + g = _ at hSum
  have hRawAll := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
  have hRaw : F + (6 - m) ≤ 5 * (K \ H).card + g := by omega
  have hMarkAll := bare_selected_spoke_deficit_center_and_shortage_bound
    hInd hH hx hxOut hLow hSpokes hF
  have hOmitted : H \ K = H \ S := by
    ext v
    simp only [S, mem_sdiff, mem_inter]
    tauto
  rw [hOmitted] at hMarkAll
  change F + bareContacts G (K \ H) x + d + s ≤ 5 * K.card + 28 + S.card at hMarkAll
  have hMarked : F + (8 - m - p) + d + s ≤ 5 * K.card + 28 + S.card := by omega
  obtain ⟨hGrade, hTens, hDeficit⟩ :=
    sole_isolate_selected_noTD_budgets (S := S) inter_subset_right hjGrade hjSpoke
      hHigh hNonmark hNoTD
  change g + 2 * z ≤ 10 * S.card at hGrade
  change g + z ≤ 9 * S.card + q at hTens
  change S.card + 2 * q ≤ d + z at hDeficit
  have hZ : z ≤ 1 := by dsimp [z]; split <;> decide
  have hShort : 2 * (1 - z) ≤ s := by
    by_cases hjS : j ∈ S
    · simp [z, hjS]
    · have hjOmit : j ∈ (H \ S).erase x := mem_erase.mpr ⟨hxj.symm, mem_sdiff.mpr ⟨hj, hjS⟩⟩
      have hjCross : bareContacts G S j ≤ bareContacts G H j :=
        card_le_card (filter_subset_filter (Bare G j) inter_subset_right)
      have hjZero : bareContacts G S j = 0 := by omega
      have hOne := single_le_sum (f := fun v => 2 - bareContacts G S v)
        (fun _ _ => Nat.zero_le _) hjOmit
      change 2 - bareContacts G S j ≤ s at hOne
      simpa [z, hjS, hjZero] using hOne
  have hThree : m = 3 := by
    have hMoves : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hMoves with h | h | h | h <;> simp [F, h] at hRaw hMarked <;> omega
  have hOne : z = 1 := by simp [F, hThree] at hMarked; omega
  have hWidthExact : S.card = 7 := by
    simp [F, hThree] at hRaw hMarked
    omega
  have hRawCap : (∑ v ∈ K, bareDegree G v) ≤ 87 := by
    simp [F, hThree] at hMarked
    omega
  have haK : a ∈ K := by
    by_contra hOut
    have hLossEq : (insert a I) \ K = insert a (I \ K) := by
      ext v
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨he | hvI, hvK⟩
        · exact Or.inl he
        · exact Or.inr ⟨hvI, hvK⟩
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hOut⟩
        · exact ⟨Or.inr h.1, h.2⟩
    rw [hLossEq, card_insert_of_notMem (fun h => haI (mem_sdiff.mp h).1)] at hLostAll
    have hCenter : 6 ≤ bareContacts G K x := by omega
    have hActualFloor : F = 84 := by simp [F, hThree]
    omega
  have hjK : j ∈ K := by
    by_contra h
    have hjS : j ∉ S := fun hjS => h (mem_inter.mp hjS).1
    simp [z, hjS] at hOne
  exact hInd hjK haK haOld.1.ne haOld.1

end Erdos151.Order67
