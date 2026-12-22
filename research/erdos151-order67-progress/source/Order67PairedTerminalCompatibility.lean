import Order67ActualLowMaskWitnesses

/-! Necessary directed compatibility checks for actual paired terminals. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The source center and the low-good members of its actual swap pair
are bare contacts of the discarded low. -/
theorem ActualLowMaskPairing.known_source_mask_subset
    {I R H good : Finset (Fin n)} {pair : Fin n → Finset (Fin n)} {center l : Fin n}
    (hPair : ActualLowMaskPairing G I R H good pair)
    (hCenter : center ∈ H) (hOld : ∀ a ∈ I, Bare G center a)
    (hl : l ∈ (I \ R) \ H) :
    insert center (pair l ∩ good) ⊆ bareHighMask G H l := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hvPair
  · have hBare := hOld l (mem_sdiff.mp (mem_sdiff.mp hl).1).1
    exact mem_bareHighMask.mpr
      ⟨hCenter, ⟨hBare.1.symm, fun ⟨u, hul, huc⟩ => hBare.2 ⟨u, huc, hul⟩⟩⟩
  · exact hPair.goodInMask l hl hvPair

open Classical in
/-- A sum of known-mask charges from distinct physical source lows fits
the receiver's omitted-low excess. A retained source low contributes zero. -/
theorem paired_terminal_known_excess_le
    {K H D : Finset (Fin n)} (known : Fin n → Finset (Fin n))
    (hInd : G.IsIndepSet K) (hLow : ∀ l ∈ D, l ∉ H)
    (hKnown : ∀ l ∈ D, known l ⊆ bareHighMask G H l) :
    (∑ l ∈ D, ((known l ∩ (K ∩ H)).card - 2)) ≤
      ∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2) := by
  have hOmitted : D \ K ⊆ (univ \ H) \ K := by
    intro l hl
    obtain ⟨hlD, hlK⟩ := mem_sdiff.mp hl
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ l, hLow l hlD⟩, hlK⟩
  have hSelectedMask (l : Fin n) (hl : l ∈ D) :
      known l ∩ (K ∩ H) ⊆ (K ∩ H) ∩ bareHighMask G H l := by
    intro v hv
    obtain ⟨hvKnown, hvSupport⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨hvSupport, hKnown l hl hvKnown⟩
  calc
    (∑ l ∈ D, ((known l ∩ (K ∩ H)).card - 2)) =
        ∑ l ∈ D \ K, ((known l ∩ (K ∩ H)).card - 2) := by
      symm
      apply sum_subset sdiff_subset
      intro l hlD hlAway
      have hlK : l ∈ K := by
        by_contra hn
        exact hlAway (mem_sdiff.mpr ⟨hlD, hn⟩)
      have hEmpty := Finset.disjoint_iff_inter_eq_empty.mp
        (chosen_high_disjoint_bareHighMask (H := H) hInd hlK)
      have hZero : (known l ∩ (K ∩ H)).card ≤ 0 := by
        simpa only [hEmpty, card_empty] using card_le_card (hSelectedMask l hlD)
      omega
    _ ≤ ∑ l ∈ D \ K, (bareContacts G K l - 2) := by
      apply sum_le_sum
      intro l hl
      have hCount : (known l ∩ (K ∩ H)).card ≤ bareContacts G (K ∩ H) l := by
        rw [bareContacts_high_eq_mask_inter_card (S := K ∩ H) (H := H) inter_subset_right l]
        exact card_le_card (hSelectedMask l (mem_sdiff.mp hl).1)
      exact Nat.sub_le_sub_right
        (hCount.trans (card_le_card (filter_subset_filter (Bare G l) inter_subset_left))) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hOmitted (fun _ _ _ => Nat.zero_le _)

open Classical in
/-- If a known mask contains the receiver center and hits two of its
chosen highs, then zero low excess and all-low-good discard pairs force
these two highs to be the actual replacement pair at that low. -/
theorem ActualLowMaskPairing.exact_hit_pair_of_zero_low_excess
    {I K H good known : Finset (Fin n)} {pair : Fin n → Finset (Fin n)} {center l : Fin n}
    (hPair : ActualLowMaskPairing G I K H good pair) (hInd : G.IsIndepSet K)
    (hOld : ∀ a, a ∈ I ↔ Bare G center a)
    (hZero : (∑ a ∈ (univ \ H) \ K, (bareContacts G K a - 2)) = 0)
    (hAllGood : ∀ a ∈ (I \ K) \ H, pair a ⊆ good)
    (hlLow : l ∉ H) (hKnown : known ⊆ bareHighMask G H l) (hCenter : center ∈ known)
    (hTwo : (known ∩ (K ∩ H)).card = 2) :
    l ∈ (I \ K) \ H ∧ pair l = known ∩ (K ∩ H) := by
  let S := K ∩ H
  let contacts := S ∩ bareHighMask G H l
  have hSharedSubset : known ∩ S ⊆ contacts := by
    intro v hv
    obtain ⟨hvKnown, hvS⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨hvS, hKnown hvKnown⟩
  have hCardLower : 2 ≤ contacts.card := by
    simpa only [S, hTwo] using card_le_card hSharedSubset
  have hBare := (mem_bareHighMask.mp (hKnown hCenter)).2
  have hlI : l ∈ I := (hOld l).mpr
    ⟨hBare.1.symm, fun ⟨u, huc, hul⟩ => hBare.2 ⟨u, hul, huc⟩⟩
  obtain ⟨hlLost, hFits⟩ := hPair.hit_old_low hInd (mem_sdiff.mpr ⟨hlI, hlLow⟩)
    (card_pos.mp (by omega : 0 < contacts.card))
  have hlOmitted : l ∈ (univ \ H) \ K :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ l, hlLow⟩, (mem_sdiff.mp (mem_sdiff.mp hlLost).1).2⟩
  have hCost := single_le_sum (f := fun a => bareContacts G K a - 2)
    (fun _ _ => Nat.zero_le _) hlOmitted
  rw [hZero] at hCost
  have hMax : bareContacts G K l ≤ 2 := by omega
  have hCardUpper : contacts.card ≤ 2 := by
    change (S ∩ bareHighMask G H l).card ≤ 2
    rw [← bareContacts_high_eq_mask_inter_card (H := H) (S := S) inter_subset_right l]
    exact (card_le_card (filter_subset_filter (Bare G l) inter_subset_left)).trans hMax
  obtain ⟨hPairCard, hPairSub, _⟩ := hPair.pairs l (mem_sdiff.mp hlLost).1
  have hPairContacts : pair l ⊆ contacts := by
    intro v hv
    have hvMask := hFits (mem_inter.mpr ⟨hv, hAllGood l hlLost hv⟩)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp (hPairSub hv)).1,
      (mem_bareHighMask.mp hvMask).1⟩, hvMask⟩
  have hPairEq := eq_of_subset_of_card_le hPairContacts
    (show contacts.card ≤ (pair l).card by simpa only [hPairCard] using hCardUpper)
  have hSharedEq := eq_of_subset_of_card_le hSharedSubset
    (show contacts.card ≤ (known ∩ S).card by simpa only [S, hTwo] using hCardUpper)
  exact ⟨hlLost, hPairEq.trans hSharedEq.symm⟩

end Erdos151.Order67
