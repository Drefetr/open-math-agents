import Order67ElevenHighThirteenAfterNine

/-! A seven-spoke high has grade at most eight in the small isolated family. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.twelve_seven_spoke_bare_grade_le_eight_of_isolation
    (c : Context G H) (hAlpha : G.indepNum = 12)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade8 : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSevenGrade : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter fun v => spokes G H v = 8).card)
    (hBudget : ∀ {I : Finset (Fin 67)} {u : Fin 67}, G.IsIndepSet I →
      u ∈ H \ I → spokes G H u ≠ 8 →
      let A := H.filter fun v => spokes G H v = 8
      2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
        2 * (A.card - (I ∩ A).card) ≤ 10 * I.card + 22 + 4 * (I ∩ H).card)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hTooLarge
  have hN : bareDegree G u = 9 := by have := hSevenGrade u hu hu7; omega
  let B := univ.filter (Bare G u)
  have hB9 : B.card = 9 := hN
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  let A := H.filter fun v => spokes G H v = 8
  have hBA : B ∩ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvB, hvA⟩ := mem_inter.mp hv
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hvA
    have huv : Bare G u v := (mem_filter.mp hvB).2
    exact hIsolated v hvH hv8 u hu
      ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hBH : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
    exact congrArg card hEq
  have hPart := bare_grade_spoke_split (G := G) (H := H) u
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hFewChosen := enlargement_chain_high_count (H := A) hChain
  rw [hBA, card_empty] at hFewChosen
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  obtain ⟨_, hSpokeKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
  rw [hB9] at hKeep
  let S := I ∩ H
  let K := I ∩ A
  have hK : (S.filter fun v => spokes G H v = 8) = K := by
    ext v
    simp [S, K, A, and_assoc]
  have hKupper : K.card ≤ A.card := card_le_card inter_subset_right
  have hMark := hBudget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    (show spokes G H u ≠ 8 by omega)
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
    2 * (A.card - K.card) ≤ 10 * I.card + 22 + 4 * S.card at hMark
  have hRawGrade : (∑ v ∈ S, bareDegree G v) + 2 * K.card ≤ 10 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + (if spokes G H v = 8 then 2 else 0) ≤ 10 := by
      have hvH := (mem_inter.mp hv).2
      by_cases hv8 : spokes G H v = 8
      · simp [hv8, hGrade8 v hvH hv8]
      · simpa [hv8] using hGrade v hvH
    have h := sum_le_sum (s := S) hAt
    rw [sum_add_distrib, ← sum_filter, hK] at h
    simpa [Nat.mul_comm] using h
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  change S.card + _ ≤ _ at hWidth
  change K.card + _ ≤ _ at hFewChosen
  change 2 ≤ A.card at hMany
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    have hBoth : K.card = 2 := by omega
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega

#print axioms Context.twelve_seven_spoke_bare_grade_le_eight_of_isolation

end Erdos151.Order67.ElevenHighThirteen
