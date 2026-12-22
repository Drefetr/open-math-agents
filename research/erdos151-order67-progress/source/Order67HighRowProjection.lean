import Order67LeafDomination

/-! High-row bounds for a terminal reached from a bare neighborhood. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The projected inequalities for a local terminal at any bare center.
`S` is its chosen high set and `p` counts its retained old highs. The
grade sum and spoke deficits are those of the actual chosen highs. -/
theorem terminal_high_row_budgets {I K H : Finset (Fin n)} {x : Fin n} {m F : ℕ}
    (hx : x ∈ H) (hH : H.card = 14) (hReach : m < I.card)
    (hOld : ∀ z ∈ I, Bare G x z) (hInd : G.IsIndepSet K)
    (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hFloor : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := K ∩ H
    let p := ((I ∩ H) ∩ K).card
    K.card = I.card + m ∧ x ∉ K ∧ (I ∩ H).card ≤ p + m ∧ S.card ≤ p + 2 * m ∧
      F + (I.card - m - 2) + (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤
        5 * (K \ H).card + (∑ z ∈ S, bareDegree G z) ∧
      F + (I.card - m - p) + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
        (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card := by
  classical
  dsimp only
  let S := K ∩ H
  let p := ((I ∩ H) ∩ K).card
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  have hOldSplit := card_sdiff_add_card_inter I K
  have hLostHigh := card_sdiff_add_card_inter (I ∩ H) K
  have hOldHighLost : ((I ∩ H) \ K).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left K inter_subset_left)).trans hLost
  have hWidth := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hContact : (I ∩ K).card ≤ bareContacts G K x := by
    apply card_le_card
    intro z hz
    obtain ⟨hzI, hzK⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzK, hOld z hzI⟩
  have hxOut : x ∉ K := by
    intro hxK
    have hPositive : 0 < (K.filter (Bare G x)).card := by
      change 0 < bareContacts G K x
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPositive
    obtain ⟨hzK, hxz⟩ := mem_filter.mp hz
    exact hInd hxK hzK hxz.1.ne hxz.1
  have hOmitted : H \ S = H \ K := by
    ext z
    simp only [S, mem_sdiff, mem_inter]
    tauto
  refine ⟨hSize, hxOut, by omega, by omega, ?_, ?_⟩
  · change F + (I.card - m - 2) + (∑ z ∈ (H \ S).erase x, (bareContacts G S z - 2)) ≤
      5 * (K \ H).card + (∑ z ∈ S, bareDegree G z)
    have hRaw := terminal_floor_add_excess_le_bare_degree_sum hInd hx hxOut hFloor
    have hGradeSplit := sum_sdiff (f := bareDegree G) (show S ⊆ K from inter_subset_left)
    change (∑ z ∈ K \ (K ∩ H), bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hGradeSplit
    rw [sdiff_inter_self_left] at hGradeSplit
    have hLowCap : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
        (∑ z ∈ K \ H, bareDegree G z) ≤ ∑ _ ∈ K \ H, 5)
    rw [hOmitted]
    change F + (bareContacts G K x - 2) +
      (∑ z ∈ (H \ K).erase x, (bareContacts G S z - 2)) + _ ≤ _ at hRaw
    omega
  · change F + (I.card - m - p) + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ S).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card
    have hKeptSplit := card_inter_add_card_sdiff (I ∩ K) H
    rw [inter_right_comm I K H] at hKeptSplit
    change p + ((I ∩ K) \ H).card = (I ∩ K).card at hKeptSplit
    have hContactLow : ((I ∩ K) \ H).card ≤ bareContacts G (K \ H) x := by
      apply card_le_card
      intro z hz
      obtain ⟨hzIK, hzH⟩ := mem_sdiff.mp hz
      obtain ⟨hzI, hzK⟩ := mem_inter.mp hzIK
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH⟩, hOld z hzI⟩
    have hMarked := bare_selected_spoke_deficit_center_and_shortage_bound hInd hH hx hxOut hLow hSpokes hFloor
    rw [hOmitted]
    change F + bareContacts G (K \ H) x + (∑ z ∈ S, (8 - bareContacts G (univ \ H) z)) +
      (∑ z ∈ (H \ K).erase x, (2 - bareContacts G S z)) ≤ 5 * K.card + 28 + S.card at hMarked
    omega

end Erdos151.Order67
