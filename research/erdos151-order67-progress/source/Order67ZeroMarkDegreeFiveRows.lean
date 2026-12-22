import Order67DiscardedLowPairs
import Order67HighLabelProjection
import Order67SoleIsolateDegreeSixRows
import Order67SoleIsolateDomination

/-! The source-9 terminal projection for the first zero-mark degree-five
label. The finite row check gives the two XI-shaped supports; the spent raw
budget then gives zero omitted-low excess for either support. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

def zeroMarkH5Label : DegreeSixLabel where
  mask x := #[8256, 8320, 12288, 12320, 12352, 200, 49, 34, 2560, 1280, 2560, 1280, 28, 31][x.val]?.getD 0
  spokes x := #[7, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 6, 5][x.val]?.getD 0

private def h5Source9SupportA : Finset (Fin 14) := {0, 1, 5, 8, 10, 12}
private def h5Source9SupportB : Finset (Fin 14) := {6, 7, 8, 10, 12, 13}

private def h5IndependentSupports : List (Fin 14) → List (Finset (Fin 14))
  | [] => [∅]
  | v :: tail =>
      let rest := h5IndependentSupports tail
      rest ++ ((rest.filter fun S => decide (Disjoint S (zeroMarkH5Label.neighbors v))).map (insert v))

private theorem h5_mem_independentSupports (vertices : List (Fin 14))
    {S : Finset (Fin 14)} (hSub : ∀ v ∈ S, v ∈ vertices)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i) :
    S ∈ h5IndependentSupports vertices := by
  induction vertices generalizing S with
  | nil =>
      have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        simpa using hSub v hv
      simp [h5IndependentSupports, hEmpty]
  | cons v tail ih =>
      rw [h5IndependentSupports, List.mem_append]
      by_cases hv : v ∈ S
      · have hSubErase (y : Fin 14) (hy : y ∈ S.erase v) : y ∈ tail := by
          rcases List.mem_cons.mp (hSub y (mem_of_mem_erase hy)) with he | ht
          · exact (ne_of_mem_erase hy he).elim
          · exact ht
        have hIndErase (i : Fin 14) (hi : i ∈ S.erase v) (j : Fin 14) (hj : j ∈ S.erase v) :
            j ∉ zeroMarkH5Label.neighbors i :=
          hInd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
        have hDis : Disjoint (S.erase v) (zeroMarkH5Label.neighbors v) :=
          Finset.disjoint_left.mpr fun y hy => hInd v hv y (mem_of_mem_erase hy)
        exact Or.inr (List.mem_map.mpr
          ⟨S.erase v, List.mem_filter.mpr ⟨ih hSubErase hIndErase, decide_eq_true hDis⟩,
            insert_erase hv⟩)
      · exact Or.inl (ih (fun y hy => (List.mem_cons.mp (hSub y hy)).resolve_left
          (fun he => hv (he ▸ hy))) hInd)

private def h5SupportsAvoiding9 : List (Finset (Fin 14)) :=
  h5IndependentSupports ((List.finRange 14).filter (· != (9 : Fin 14)))

private theorem h5_mem_supportsAvoiding9 {S : Finset (Fin 14)}
    (hOut : (9 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i) :
    S ∈ h5SupportsAvoiding9 :=
  h5_mem_independentSupports _ (fun y hy => by
    have hNe : y ≠ 9 := fun he => hOut (he ▸ hy)
    simp [hNe]) hInd

private def h5RowArithmetic (m : Nat) (S : Finset (Fin 14)) : Prop :=
  m ≤ 3 ∧ 2 ≤ zeroMarkH5Label.crossings 9 S + m ∧
    S.card ≤ zeroMarkH5Label.crossings 9 S + 2 * m ∧
    degreeSixFloor m + (9 - m - 2) + zeroMarkH5Label.excess 9 S ≤
      5 * (9 + m - S.card) + ∑ v ∈ S, zeroMarkH5Label.grade v ∧
    degreeSixFloor m + (9 - m - zeroMarkH5Label.crossings 9 S) +
      (∑ v ∈ S, (8 - zeroMarkH5Label.spokes v)) + zeroMarkH5Label.shortage 9 S ≤
        5 * (9 + m) + 28 + S.card

private instance (m : Nat) (S : Finset (Fin 14)) : Decidable (h5RowArithmetic m S) := by
  classical
  unfold h5RowArithmetic
  infer_instance

private def h5Source9RowCheck : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun m =>
    h5SupportsAvoiding9.all fun S =>
      decide (h5RowArithmetic m S →
        (m = 2 ∧ S = h5Source9SupportA) ∨ (m = 2 ∧ S = h5Source9SupportB))

private theorem h5Source9RowCheck_sound {m : Nat} {S : Finset (Fin 14)}
    (hCheck : h5Source9RowCheck = true) (hOut : (9 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5RowArithmetic m S) :
    (m = 2 ∧ S = h5Source9SupportA) ∨ (m = 2 ∧ S = h5Source9SupportB) := by
  have hm : m ∈ ([0, 1, 2, 3] : List Nat) := by
    have hmle := hRow.1
    simp
    omega
  have hMem := h5_mem_supportsAvoiding9 hOut hInd
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hMem
  exact (of_decide_eq_true hAll) hRow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem h5_source9_row {m : Nat} {S : Finset (Fin 14)}
    (hOut : (9 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5RowArithmetic m S) :
    (m = 2 ∧ S = h5Source9SupportA) ∨ (m = 2 ∧ S = h5Source9SupportB) :=
  h5Source9RowCheck_sound (by decide +kernel) hOut hInd hRow

/-- Ambient hypotheses for the fixed degree-five label. -/
structure ZeroMarkH5Ambient (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n) : Prop where
  bare : ∀ i j, j ∈ zeroMarkH5Label.neighbors i ↔ Bare G (e i) (e j)
  spokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = zeroMarkH5Label.spokes i
  lowDegree : ∀ z ∉ univ.map e, bareDegree G z ≤ 5
  maxIndependent : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12
  floors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
    let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
    (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
      (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)

open Classical in
theorem ZeroMarkH5Ambient.grade {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkH5Ambient G e) (i : Fin 14) :
    bareDegree G (e i) = zeroMarkH5Label.grade i := by
  have hHigh := bareContacts_map_high_labels e zeroMarkH5Label.neighbors h.bare univ i
  have hPart := bareContacts_partition (G := G) (I := univ) (H := univ.map e) (e i)
  rw [univ_inter, h.spokes, hHigh, univ_inter] at hPart
  simpa [DegreeSixLabel.grade, Nat.add_comm, bareDegree, bareContacts] using hPart.symm

theorem ZeroMarkH5Ambient.old {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkH5Ambient G e) (i : Fin 14) (z : Fin n) :
    z ∈ bareNeighborhood G (e i) ↔ Bare G (e i) z := by
  simp [bareNeighborhood]

private theorem ZeroMarkH5Ambient.rawBound {e : Fin 14 ↪ Fin n}
    (h : ZeroMarkH5Ambient G e) (K : Finset (Fin n)) :
    (∑ z ∈ K, bareDegree G z) ≤
      5 * (K.card - (highLabels e K).card) +
        ∑ i ∈ highLabels e K, zeroMarkH5Label.grade i := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  have hMapped : (highLabels e K).map e = K ∩ H := highLabels_map e K
  have hCard := card_inter_add_card_sdiff K H
  rw [← hMapped, card_map] at hCard
  have hLow := sum_le_sum (fun z hz => h.lowDegree z (mem_sdiff.mp hz).2)
    (s := K \ H) (g := fun _ => 5)
  simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at hLow
  have hNature := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left, ← hMapped, sum_map] at hNature
  simp only [h.grade] at hNature
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
/-- The actual source-9 terminal has one of the two exact high supports and
zero omitted-low excess. This is the source-9 input needed by the
degree-five exceptional-pair contradiction. -/
theorem zero_mark_h5_source9_terminal
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) :
    ∃ K : Finset (Fin n), ∃ m : Nat,
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 9)) K m ∧
      (m = 2 ∧ highLabels e K = h5Source9SupportA ∨
        m = 2 ∧ highLabels e K = h5Source9SupportB) ∧
      (∑ z ∈ (univ \ (univ.map e)) \ K, (bareContacts G K z - 2)) = 0 := by
  classical
  let I := bareNeighborhood G (e 9)
  let H := (univ : Finset (Fin 14)).map e
  have hH : H.card = 14 := by simp [H]
  have hMember : e 9 ∈ H := mem_map.mpr ⟨9, mem_univ _, rfl⟩
  have hI : I.card = 9 := (h.grade 9).trans (by decide)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e 9) z := by
    exact h.old 9 z
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hIndI
  have hSize : K.card = 9 + m := by
    have := (enlargement_chain_bounds hChain.toEnlargementChain).1
    omega
  have hm : m ≤ 3 := by
    have hMaxK := h.maxIndependent K hInd
    omega
  have hPack := h.floors K hLocal
  have hFloor : degreeSixFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    interval_cases m <;> simp [degreeSixFloor] <;> omega
  have hLow (z : Fin n) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    apply h.lowDegree z
    simpa [H] using hz
  have hSpokes : ∀ i : Fin 14, zeroMarkH5Label.spokes i ≤ 8 := by
    intro i
    fin_cases i <;> decide
  obtain ⟨hSizeBud, hXOut, hIndS, hRetain, hWidth, hRaw, hMarked⟩ :=
    labelled_high_terminal_budgets e zeroMarkH5Label.neighbors zeroMarkH5Label.grade
      zeroMarkH5Label.spokes h.bare h.grade h.spokes (by omega) hOld
      hInd hChain hLow hSpokes hFloor
  let S := highLabels e K
  have hOldHighCount : (zeroMarkH5Label.neighbors 9).card = 2 := by decide
  have hRow : h5RowArithmetic m S := by
    unfold h5RowArithmetic
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · have hRetain' : (zeroMarkH5Label.neighbors 9).card ≤
          (zeroMarkH5Label.neighbors 9 ∩ S).card + m := by
        simpa [DegreeSixLabel.crossings] using hRetain
      rw [hOldHighCount] at hRetain'
      simpa [DegreeSixLabel.crossings] using hRetain'
    · simpa [DegreeSixLabel.crossings] using hWidth
    · simpa [DegreeSixLabel.excess, DegreeSixLabel.crossings, S, inter_comm, hI] using hRaw
    · simpa [DegreeSixLabel.shortage, DegreeSixLabel.crossings, S, inter_comm, hI] using hMarked
  have hRows := h5_source9_row hXOut hIndS hRow
  have hSupports : S = h5Source9SupportA ∨ S = h5Source9SupportB := by
    rcases hRows with ⟨hm, hS⟩ | ⟨hm, hS⟩
    · exact Or.inl hS
    · exact Or.inr hS
  have hSCard : S.card = 6 := by
    rcases hSupports with hS | hS <;> rw [hS] <;> decide
  have hMapped : S.map e = K ∩ H := highLabels_map e K
  have hKSize : K.card = 11 := by omega
  have hCenterOut : e 9 ∉ K := by
    intro he
    exact hXOut ((mem_highLabels e K 9).mpr he)
  have hCenterContact : 7 ≤ bareContacts G K (e 9) := by
    have hLost := (enlargement_chain_bounds hChain.toEnlargementChain).2.1
    have hPart := card_sdiff_add_card_inter I K
    have hKeep : (I ∩ K).card ≤ bareContacts G K (e 9) := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (hOld z).mp (mem_inter.mp hz).1⟩
    rw [hI] at hPart
    omega
  have hFloor11 : 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    exact (hPack.2.2.1 hKSize)
  have hCross (i : Fin 14) : bareContacts G (K ∩ H) (e i) =
      (S ∩ zeroMarkH5Label.neighbors i).card := by
    rw [← hMapped]
    exact bareContacts_map_high_labels e zeroMarkH5Label.neighbors h.bare S i
  have hOffMap : ((univ \ S).erase (9 : Fin 14)).map e = (H \ K).erase (e 9) := by
    have h0 : ((univ \ S).erase (9 : Fin 14)).map e =
        (H \ (K ∩ H)).erase (e 9) := by
      rw [map_erase, Finset.map_sdiff, hMapped]
    have hSet : H \ (K ∩ H) = H \ K := by
      ext z
      simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨hzH, hzNot⟩
        exact ⟨hzH, fun hzK => hzNot ⟨hzK, hzH⟩⟩
      · rintro ⟨hzH, hzK⟩
        exact ⟨hzH, fun hzKH => hzK hzKH.1⟩
    rw [hSet] at h0
    exact h0
  have hExcessMap :
      (∑ z ∈ (H \ K).erase (e 9), (bareContacts G (K ∩ H) z - 2)) =
        ∑ i ∈ (univ \ S).erase (9 : Fin 14),
          ((S ∩ zeroMarkH5Label.neighbors i).card - 2) := by
    rw [← hOffMap, sum_map]
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun k : Nat => k - 2) (hCross i)
  have hZero :
      (∑ z ∈ (univ \ H) \ K, (bareContacts G K z - 2)) = 0 := by
    rcases hSupports with hSA | hSB
    · have hRawKA : (∑ z ∈ K, bareDegree G z) ≤ 79 := by
        have hRawK := h.rawBound K
        change (∑ z ∈ K, bareDegree G z) ≤
          5 * (K.card - S.card) + ∑ i ∈ S, zeroMarkH5Label.grade i at hRawK
        rw [hKSize, hSCard, hSA] at hRawK
        exact hRawK.trans (by decide)
      have hSpentA : 79 ≤ 74 + (bareContacts G K (e 9) - 2) +
          ∑ z ∈ (H \ K).erase (e 9), (bareContacts G (K ∩ H) z - 2) := by
        have hNonneg : 0 ≤ ∑ z ∈ (H \ K).erase (e 9),
            (bareContacts G (K ∩ H) z - 2) := Nat.zero_le _
        omega
      exact (terminal_caps_of_spent_high_budget hInd hMember hCenterOut
        hFloor11 hRawKA hSpentA).1
    · have hRawKB : (∑ z ∈ K, bareDegree G z) ≤ 80 := by
        have hRawK := h.rawBound K
        change (∑ z ∈ K, bareDegree G z) ≤
          5 * (K.card - S.card) + ∑ i ∈ S, zeroMarkH5Label.grade i at hRawK
        rw [hKSize, hSCard, hSB] at hRawK
        exact hRawK.trans (by decide)
      have hExcessB : 1 ≤
          ∑ i ∈ (univ \ S).erase (9 : Fin 14),
            ((S ∩ zeroMarkH5Label.neighbors i).card - 2) := by
        rw [hSB]
        decide
      have hExcessAmbient : 1 ≤
          ∑ z ∈ (H \ K).erase (e 9), (bareContacts G (K ∩ H) z - 2) := by
        rw [hExcessMap]
        exact hExcessB
      have hSpentB : 80 ≤ 74 + (bareContacts G K (e 9) - 2) +
          ∑ z ∈ (H \ K).erase (e 9), (bareContacts G (K ∩ H) z - 2) := by
        omega
      exact (terminal_caps_of_spent_high_budget hInd hMember hCenterOut
        hFloor11 hRawKB hSpentB).1
  refine ⟨K, m, hInd, hLocal, hChain, ?_, ?_⟩
  · rcases hRows with ⟨hm, hS⟩ | ⟨hm, hS⟩
    · exact Or.inl ⟨hm, by simpa [S] using hS⟩
    · exact Or.inr ⟨hm, by simpa [S] using hS⟩
  · simpa [H] using hZero

private def h5SupportsAvoiding12 : List (Finset (Fin 14)) :=
  h5IndependentSupports ((List.finRange 14).filter (· != (12 : Fin 14)))

private theorem h5_mem_supportsAvoiding12 {S : Finset (Fin 14)}
    (hOut : (12 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i) :
    S ∈ h5SupportsAvoiding12 :=
  h5_mem_independentSupports _ (fun y hy => by
    have hNe : y ≠ 12 := fun he => hOut (he ▸ hy)
    simp [hNe]) hInd

/-- The ten raw and marked terminal candidates at source 12. -/
def h5Source12Rows : List (Nat × Finset (Fin 14)) :=
  [ (1, {2, 3, 4, 7, 8}), (1, {2, 3, 4, 7, 9}), (1, {2, 3, 4, 7, 10}),
    (1, {2, 3, 4, 8, 10}), (1, {2, 3, 4, 7, 11}), (1, {2, 3, 4, 9, 11}),
    (2, {0, 1, 2, 3, 4, 8, 10}), (2, {0, 2, 3, 4, 7, 8, 10}),
    (2, {0, 1, 2, 3, 4, 9, 11}), (2, {0, 2, 3, 4, 7, 9, 11}) ]

private def h5Source12RowArithmetic (m : Nat) (S : Finset (Fin 14)) : Prop :=
  m ≤ 3 ∧ 3 ≤ zeroMarkH5Label.crossings 12 S + m ∧
    S.card ≤ zeroMarkH5Label.crossings 12 S + 2 * m ∧
    degreeSixFloor m + (9 - m - 2) + zeroMarkH5Label.excess 12 S ≤
      5 * (9 + m - S.card) + ∑ v ∈ S, zeroMarkH5Label.grade v ∧
    degreeSixFloor m + (9 - m - zeroMarkH5Label.crossings 12 S) +
      (∑ v ∈ S, (8 - zeroMarkH5Label.spokes v)) + zeroMarkH5Label.shortage 12 S ≤
        5 * (9 + m) + 28 + S.card

private instance (m : Nat) (S : Finset (Fin 14)) :
    Decidable (h5Source12RowArithmetic m S) := by
  unfold h5Source12RowArithmetic
  infer_instance

private def h5Source12RowCheck : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun m =>
    h5SupportsAvoiding12.all fun S =>
      decide (h5Source12RowArithmetic m S → (m, S) ∈ h5Source12Rows)

private theorem h5Source12RowCheck_sound {m : Nat} {S : Finset (Fin 14)}
    (hCheck : h5Source12RowCheck = true) (hOut : (12 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5Source12RowArithmetic m S) : (m, S) ∈ h5Source12Rows := by
  have hm : m ∈ ([0, 1, 2, 3] : List Nat) := by
    have hmle := hRow.1
    simp
    omega
  have hMem := h5_mem_supportsAvoiding12 hOut hInd
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hMem
  exact (of_decide_eq_true hAll) hRow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem h5_source12_row {m : Nat} {S : Finset (Fin 14)}
    (hOut : (12 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5Source12RowArithmetic m S) : (m, S) ∈ h5Source12Rows :=
  h5Source12RowCheck_sound (by decide +kernel) hOut hInd hRow

private def h5Source12FullGrowthCheck : Bool :=
  h5Source12Rows.all fun r =>
    decide (zeroMarkH5Label.neighbors 12 ⊆ r.2 ∧
      r.2.card = zeroMarkH5Label.crossings 12 r.2 + 2 * r.1)

private theorem h5_source12_rows_full_growth {m : Nat} {S : Finset (Fin 14)}
    (hRow : (m, S) ∈ h5Source12Rows) :
    zeroMarkH5Label.neighbors 12 ⊆ S ∧
      S.card = zeroMarkH5Label.crossings 12 S + 2 * m := by
  have hCheck : h5Source12FullGrowthCheck = true := by decide +kernel
  have hAll := List.all_eq_true.mp hCheck (m, S) hRow
  exact of_decide_eq_true hAll

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
/-- Every source-12 terminal in the fixed label is one of the finite raw and
marked rows, and each candidate is full high-growth. In particular, the
exceptional seven-high support has the saturated two-move rank. -/
theorem zero_mark_h5_source12_terminal
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) :
    ∃ K : Finset (Fin n), ∃ m : Nat,
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 12)) K m ∧
      (m, highLabels e K) ∈ h5Source12Rows ∧
      zeroMarkH5Label.neighbors 12 ⊆ highLabels e K ∧
      (highLabels e K).card = zeroMarkH5Label.crossings 12 (highLabels e K) + 2 * m := by
  classical
  let I := bareNeighborhood G (e 12)
  let H := (univ : Finset (Fin 14)).map e
  have hMember : e 12 ∈ H := mem_map.mpr ⟨12, mem_univ _, rfl⟩
  have hI : I.card = 9 := (h.grade 12).trans (by decide)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e 12) z := h.old 12 z
  have hIndI : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  obtain ⟨K, m, hInd, hLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hIndI
  have hSize : K.card = 9 + m := by
    have := (enlargement_chain_bounds hChain.toEnlargementChain).1
    omega
  have hm : m ≤ 3 := by
    have hMaxK := h.maxIndependent K hInd
    omega
  have hPack := h.floors K hLocal
  have hFloor : degreeSixFloor m ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    interval_cases m <;> simp [degreeSixFloor] <;> omega
  have hLow (z : Fin n) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    apply h.lowDegree z
    simpa [H] using hz
  have hSpokes : ∀ i : Fin 14, zeroMarkH5Label.spokes i ≤ 8 := by
    intro i
    fin_cases i <;> decide
  obtain ⟨_, hXOut, hIndS, hRetain, hWidth, hRaw, hMarked⟩ :=
    labelled_high_terminal_budgets e zeroMarkH5Label.neighbors zeroMarkH5Label.grade
      zeroMarkH5Label.spokes h.bare h.grade h.spokes (by omega) hOld
      hInd hChain hLow hSpokes hFloor
  let S := highLabels e K
  have hOldHighCount : (zeroMarkH5Label.neighbors 12).card = 3 := by decide
  have hRow : h5Source12RowArithmetic m S := by
    unfold h5Source12RowArithmetic
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · have hRetain' : (zeroMarkH5Label.neighbors 12).card ≤
          (zeroMarkH5Label.neighbors 12 ∩ S).card + m := by
        simpa [DegreeSixLabel.crossings] using hRetain
      rw [hOldHighCount] at hRetain'
      simpa [DegreeSixLabel.crossings] using hRetain'
    · simpa [DegreeSixLabel.crossings] using hWidth
    · simpa [DegreeSixLabel.excess, DegreeSixLabel.crossings, S, inter_comm, hI] using hRaw
    · simpa [DegreeSixLabel.shortage, DegreeSixLabel.crossings, S, inter_comm, hI] using hMarked
  have hRows := h5_source12_row hXOut hIndS hRow
  have hFull := h5_source12_rows_full_growth hRows
  exact ⟨K, m, hInd, hLocal, hChain, hRows, by simpa [S] using hFull.1,
    by simpa [S] using hFull.2⟩

end Erdos151.Order67
