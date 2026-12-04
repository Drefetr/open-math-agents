import Order67ZeroMarkDegreeFiveRows

/-! A source-0 terminal projection for the fixed degree-five label.

This repeats the small finite independent-support check at center 0, while
reusing the verified ambient packing and terminal-budget bridge from the
source-9 module. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private def h5ZeroIndependentSupports : List (Fin 14) → List (Finset (Fin 14))
  | [] => [∅]
  | v :: tail =>
      let rest := h5ZeroIndependentSupports tail
      rest ++ ((rest.filter fun S => decide (Disjoint S (zeroMarkH5Label.neighbors v))).map (insert v))

private theorem h5Zero_mem_independentSupports (vertices : List (Fin 14))
    {S : Finset (Fin 14)} (hSub : ∀ v ∈ S, v ∈ vertices)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i) :
    S ∈ h5ZeroIndependentSupports vertices := by
  induction vertices generalizing S with
  | nil =>
      have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        simpa using hSub v hv
      simp [h5ZeroIndependentSupports, hEmpty]
  | cons v tail ih =>
      rw [h5ZeroIndependentSupports, List.mem_append]
      by_cases hv : v ∈ S
      · have hSubErase (y : Fin 14) (hy : y ∈ S.erase v) : y ∈ tail := by
          rcases List.mem_cons.mp (hSub y (mem_of_mem_erase hy)) with he | ht
          · exact (ne_of_mem_erase hy he).elim
          · exact ht
        have hIndErase (i : Fin 14) (hi : i ∈ S.erase v) (j : Fin 14)
            (hj : j ∈ S.erase v) : j ∉ zeroMarkH5Label.neighbors i :=
          hInd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
        have hDis : Disjoint (S.erase v) (zeroMarkH5Label.neighbors v) :=
          Finset.disjoint_left.mpr fun y hy => hInd v hv y (mem_of_mem_erase hy)
        exact Or.inr (List.mem_map.mpr
          ⟨S.erase v, List.mem_filter.mpr ⟨ih hSubErase hIndErase, decide_eq_true hDis⟩,
            insert_erase hv⟩)
      · exact Or.inl (ih (fun y hy => (List.mem_cons.mp (hSub y hy)).resolve_left
          (fun he => hv (he ▸ hy))) hInd)

private def h5ZeroSupportsAvoiding0 : List (Finset (Fin 14)) :=
  h5ZeroIndependentSupports ((List.finRange 14).filter (· != (0 : Fin 14)))

private theorem h5Zero_mem_supportsAvoiding0 {S : Finset (Fin 14)}
    (hOut : (0 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i) :
    S ∈ h5ZeroSupportsAvoiding0 :=
  h5Zero_mem_independentSupports _ (fun y hy => by
    have hNe : y ≠ 0 := fun he => hOut (he ▸ hy)
    simp [hNe]) hInd

private def h5ZeroRowArithmetic (m : Nat) (S : Finset (Fin 14)) : Prop :=
  m ≤ 3 ∧ 2 ≤ zeroMarkH5Label.crossings 0 S + m ∧
    S.card ≤ zeroMarkH5Label.crossings 0 S + 2 * m ∧
    degreeSixFloor m + (9 - m - 2) + zeroMarkH5Label.excess 0 S ≤
      5 * (9 + m - S.card) + ∑ v ∈ S, zeroMarkH5Label.grade v ∧
    degreeSixFloor m + (9 - m - zeroMarkH5Label.crossings 0 S) +
      (∑ v ∈ S, (8 - zeroMarkH5Label.spokes v)) + zeroMarkH5Label.shortage 0 S ≤
        5 * (9 + m) + 28 + S.card

private instance (m : Nat) (S : Finset (Fin 14)) : Decidable (h5ZeroRowArithmetic m S) := by
  classical
  unfold h5ZeroRowArithmetic
  infer_instance

private def h5ZeroRowCheck : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun m =>
    h5ZeroSupportsAvoiding0.all fun S =>
      decide (h5ZeroRowArithmetic m S →
        (m = 2 ∧ S = {6, 7, 8, 10, 12, 13}) ∨
        (m = 2 ∧ S = {6, 7, 9, 11, 12, 13}))

private theorem h5ZeroRowCheck_sound {m : Nat} {S : Finset (Fin 14)}
    (hCheck : h5ZeroRowCheck = true) (hOut : (0 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5ZeroRowArithmetic m S) :
    (m = 2 ∧ S = {6, 7, 8, 10, 12, 13}) ∨
      (m = 2 ∧ S = {6, 7, 9, 11, 12, 13}) := by
  have hm : m ∈ ([0, 1, 2, 3] : List Nat) := by
    have hmle := hRow.1
    simp
    omega
  have hMem := h5Zero_mem_supportsAvoiding0 hOut hInd
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hMem
  exact (of_decide_eq_true hAll) hRow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem h5_zero_row {m : Nat} {S : Finset (Fin 14)}
    (hOut : (0 : Fin 14) ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ zeroMarkH5Label.neighbors i)
    (hRow : h5ZeroRowArithmetic m S) :
    (m = 2 ∧ S = {6, 7, 8, 10, 12, 13}) ∨
      (m = 2 ∧ S = {6, 7, 9, 11, 12, 13}) :=
  h5ZeroRowCheck_sound (by decide +kernel) hOut hInd hRow

/-- The actual source-0 terminal support and rank classification. -/
theorem zero_mark_h5_source0_terminal
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) :
    ∃ K : Finset (Fin n), ∃ m : Nat,
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 0)) K m ∧
      (m = 2 ∧ highLabels e K = {6, 7, 8, 10, 12, 13} ∨
        m = 2 ∧ highLabels e K = {6, 7, 9, 11, 12, 13}) := by
  classical
  let I := bareNeighborhood G (e 0)
  let H := (univ : Finset (Fin 14)).map e
  have hMember : e 0 ∈ H := mem_map.mpr ⟨0, mem_univ _, rfl⟩
  have hI : I.card = 9 := (h.grade 0).trans (by decide)
  have hOld (z : Fin n) : z ∈ I ↔ Bare G (e 0) z := h.old 0 z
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
  have hOldHighCount : (zeroMarkH5Label.neighbors 0).card = 2 := by decide
  have hRow : h5ZeroRowArithmetic m S := by
    unfold h5ZeroRowArithmetic
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · have hRetain' : (zeroMarkH5Label.neighbors 0).card ≤
          (zeroMarkH5Label.neighbors 0 ∩ S).card + m := by
        simpa [DegreeSixLabel.crossings] using hRetain
      rw [hOldHighCount] at hRetain'
      simpa [DegreeSixLabel.crossings] using hRetain'
    · simpa [DegreeSixLabel.crossings] using hWidth
    · simpa [DegreeSixLabel.excess, DegreeSixLabel.crossings, S, inter_comm, hI] using hRaw
    · simpa [DegreeSixLabel.shortage, DegreeSixLabel.crossings, S, inter_comm, hI] using hMarked
  have hRows := h5_zero_row hXOut hIndS hRow
  rcases hRows with hA | hB
  · exact ⟨K, m, hInd, hLocal, hChain, Or.inl hA⟩
  · exact ⟨K, m, hInd, hLocal, hChain, Or.inr hB⟩

end Erdos151.Order67
