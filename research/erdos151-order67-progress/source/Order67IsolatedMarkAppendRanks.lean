import Order67IsolatedSpokePurity

/-! Rank restrictions for an independent high appended at an isolated
eight-spoke mark. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- An independent high append to the eight bare lows of an isolated mark
produces a terminal row with the stated raw and marked budgets. The term
`8-k` records the old low neighbors retained after `k` moves following the
initial append. -/
theorem isolated_mark_append_projection
    {I K H : Finset (Fin n)} {x y : Fin n} {k : Nat}
    (hH : H.card = 14) (hx : x ∈ H)
    (hIcard : I.card = 8) (hIHigh : I ∩ H = ∅)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hyH : y ∈ H) (hyI : y ∉ I)
    (hChain : OrdinaryEnlargementChain G (insert y I) K k)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S →
      (S.card = 9 → 52 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 10 → 63 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 11 → 74 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2) ∧
      (S.card = 12 → 84 ≤ ∑ z ∈ univ \ S, min (bareContacts G S z) 2))
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hCenterIsolated : bareContacts G H x = 0) :
    let S := K ∩ H
    let d := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
    let s := ∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)
    K.card = 9 + k ∧ k ≤ 3 ∧ S.card ≤ 1 + 2 * k ∧
      8 - k ≤ bareContacts G (K \ H) x ∧
      (if k = 0 then 52 else if k = 1 then 63 else if k = 2 then 74 else 84) + 5 * S.card ≤
        39 + 6 * k + (∑ z ∈ S, bareDegree G z) ∧
      (if k = 0 then 52 else if k = 1 then 63 else if k = 2 then 74 else 84) + (8 - k) + d + s ≤
        5 * K.card + 28 + S.card := by
  classical
  have hAppendStep : OrdinaryEnlargementStep G I (insert y I) := by
    refine ⟨card_insert_of_notMem hyI, ?_, ?_⟩
    · have hEmpty : I \ insert y I = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert y I)
      simp [hEmpty]
    · intro a ha b hb
      exact False.elim ((mem_sdiff.mp ha).2 (mem_insert_of_mem (mem_sdiff.mp ha).1))
  have hTotal : OrdinaryEnlargementChain G I K (k + 1) := .step hAppendStep hChain
  have hBounds := enlargement_chain_bounds hChain.toEnlargementChain
  have hKCard : K.card = 9 + k := by
    have hStart := hBounds.1
    simp [hyI, hIcard] at hStart
    omega
  have hKMax := hMax K hInd
  have hk : k ≤ 3 := by omega
  let S := K ∩ H
  let F := if k = 0 then 52 else if k = 1 then 63 else if k = 2 then 74 else 84
  have hF : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := hFloor K hInd hLocal
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with h | h | h | h
    · simpa [F, hKCard, h] using h9 (by omega)
    · simpa [F, hKCard, h] using h10 (by omega)
    · simpa [F, hKCard, h] using h11 (by omega)
    · simpa [F, hKCard, h] using h12 (by omega)
  have hProjection := terminal_high_row_budgets (m := k + 1) (F := F)
    hx hH (by omega) hOld hInd hTotal hLow hSpokes hF
  have hxOut : x ∉ K := hProjection.2.1
  have hHighCount := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hWidth : S.card ≤ 1 + 2 * k := by
    have hStart : (insert y I ∩ H).card = 1 := by
      have hI : I ∩ H = ∅ := hIHigh
      simp [hI, hyH]
    change S.card + _ ≤ _ at hHighCount
    rw [hStart] at hHighCount
    omega
  have hLost := hBounds.2.1
  have hSub : I \ K ⊆ (insert y I) \ K := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
  have hLostI : (I \ K).card ≤ k := (card_le_card hSub).trans hLost
  have hOldRetained : 8 - k ≤ (I ∩ K).card := by
    have hParts := card_sdiff_add_card_inter I K
    rw [hIcard] at hParts
    omega
  have hCenterContacts : 8 - k ≤ bareContacts G (K \ H) x := by
    calc
      8 - k ≤ (I ∩ K).card := hOldRetained
      _ ≤ bareContacts G (K \ H) x := by
        apply card_le_card
        intro z hz
        have hzI := (mem_inter.mp hz).1
        have hzK := (mem_inter.mp hz).2
        have hzNotH : z ∉ H := by
          intro hzH
          have : z ∈ I ∩ H := mem_inter.mpr ⟨hzI, hzH⟩
          simpa [hIHigh] using this
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzNotH⟩, hOld z hzI⟩
  have hKHigh : bareContacts G (K ∩ H) x = 0 := by
    have hSub : (K ∩ H).filter (Bare G x) ⊆ H.filter (Bare G x) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩
    have hCard : ((K ∩ H).filter (Bare G x)).card ≤ (H.filter (Bare G x)).card := card_le_card hSub
    have hHighZero : (H.filter (Bare G x)).card = 0 := by simpa [bareContacts] using hCenterIsolated
    change ((K ∩ H).filter (Bare G x)).card = 0
    omega
  have hCenterWhole : bareContacts G K x = bareContacts G (K \ H) x := by
    have hPart := bareContacts_partition (G := G) (I := K) (H := H) x
    rw [hKHigh] at hPart
    simpa using hPart.symm
  have hRawStrong := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hF
  have hRaw0 : F + (bareContacts G K x - 2) ≤ ∑ z ∈ K, bareDegree G z := by omega
  have hCenterK : 8 - k ≤ bareContacts G K x := by simpa [hCenterWhole] using hCenterContacts
  have hCenterExcess : 6 - k ≤ bareContacts G K x - 2 := by omega
  have hRaw1 : F + (6 - k) ≤ ∑ z ∈ K, bareDegree G z := by omega
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ z ∈ K \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hSplit
  have hLowSum : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
      (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _z ∈ K \ H, 5)
  have hRawExpanded : F + (6 - k) ≤
      (∑ z ∈ K \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) := by
    rw [hSplit]
    exact hRaw1
  have hCardSplit := card_sdiff_add_card_inter K H
  have hCardLow : (K \ H).card + S.card = K.card := by
    simpa [S] using hCardSplit
  have hRawHigh : F + 5 * S.card ≤ 39 + 6 * k + (∑ z ∈ S, bareDegree G z) := by omega
  have hMarked := bare_selected_spoke_deficit_center_and_shortage_bound
    hInd hH hx hxOut hLow hSpokes hF
  have hMarkStart : F + (8 - k) +
      (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤
      F + bareContacts G (K \ H) x +
      (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) := by omega
  have hMarkedFinal : F + (8 - k) +
      (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤
      5 * K.card + 28 + S.card := hMarkStart.trans (by simpa [S] using hMarked)
  dsimp [S, F] at hWidth hCenterContacts hRawHigh hMarkedFinal ⊢
  exact ⟨hKCard, hk, hWidth, hCenterContacts, hRawHigh, hMarkedFinal⟩

end Erdos151.Order67
