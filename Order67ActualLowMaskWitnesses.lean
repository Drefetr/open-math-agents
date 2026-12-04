import Order67MaskPresenceBatch
import Order67SaturatedTerminalLowWitnesses

/-! Physical bare high-contact masks and actual saturated-swap witnesses. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- A selected vertex has no bare hit in the selected high support. -/
theorem chosen_high_disjoint_bareHighMask {K H : Finset (Fin n)} {l : Fin n}
    (hInd : G.IsIndepSet K) (hl : l ∈ K) :
    Disjoint (K ∩ H) (bareHighMask G H l) := by
  apply Finset.disjoint_left.mpr
  intro v hv hMask
  have hEdge := (mem_bareHighMask.mp hMask).2.1
  exact hInd hl (mem_inter.mp hv).1 hEdge.ne hEdge

/-- A bare high hit at an old low forces that low to be discarded. -/
theorem old_low_discarded_of_mask_hit {I K H : Finset (Fin n)} {l : Fin n}
    (hInd : G.IsIndepSet K) (hl : l ∈ I \ H)
    (hHit : ((K ∩ H) ∩ bareHighMask G H l).Nonempty) :
    l ∈ (I \ K) \ H := by
  obtain ⟨hlI, hlH⟩ := mem_sdiff.mp hl
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hlI, ?_⟩, hlH⟩
  intro hlK
  obtain ⟨v, hv⟩ := hHit
  exact Finset.disjoint_left.mp (chosen_high_disjoint_bareHighMask hInd hlK)
    (mem_inter.mp hv).1 (mem_inter.mp hv).2

open Classical in
/-- Count each physical low of every catalogued mask with its chosen-high
excess weight. Selected lows contribute zero, and the others pay from the
ambient omitted-low excess. -/
theorem actual_low_mask_catalogue_excess_le {K H : Finset (Fin n)}
    (hInd : G.IsIndepSet K) (catalogue : Finset (Finset (Fin n))) :
    (∑ T ∈ catalogue, ((univ \ H).filter fun l => bareHighMask G H l = T).card *
      ((K ∩ H ∩ T).card - 2)) ≤
      ∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2) := by
  let lows := (univ : Finset (Fin n)) \ H
  let mask := bareHighMask G H
  let weight := fun T : Finset (Fin n) => (K ∩ H ∩ T).card - 2
  let catalogued := lows.filter fun l => mask l ∈ catalogue
  have hSubset : catalogued \ K ⊆ lows \ K :=
    sdiff_subset_sdiff_left K (filter_subset _ _)
  have hWeights (l : Fin n) : weight (mask l) ≤ bareContacts G K l - 2 := by
    change (K ∩ H ∩ bareHighMask G H l).card - 2 ≤ bareContacts G K l - 2
    rw [← bareContacts_high_eq_mask_inter_card (S := K ∩ H) (H := H) inter_subset_right l]
    exact Nat.sub_le_sub_right
      (card_le_card (filter_subset_filter (Bare G l) inter_subset_left)) 2
  calc
    (∑ T ∈ catalogue, (lows.filter fun l => mask l = T).card * weight T) =
        ∑ l ∈ catalogued, weight (mask l) := by
      simpa only [sum_const, Nat.nsmul_eq_mul] using
        (sum_fiberwise_eq_sum_filter' lows catalogue mask weight)
    _ = ∑ l ∈ catalogued \ K, weight (mask l) := by
      symm
      apply sum_subset sdiff_subset
      intro l hl hlAway
      have hlK : l ∈ K := by
        by_contra hn
        exact hlAway (mem_sdiff.mpr ⟨hl, hn⟩)
      have hEmpty := Finset.disjoint_iff_inter_eq_empty.mp
        (chosen_high_disjoint_bareHighMask (H := H) hInd hlK)
      change (K ∩ H ∩ bareHighMask G H l).card - 2 = 0
      simp [hEmpty]
    _ ≤ ∑ l ∈ catalogued \ K, (bareContacts G K l - 2) := sum_le_sum fun l _ => hWeights l
    _ ≤ ∑ l ∈ lows \ K, (bareContacts G K l - 2) :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => Nat.zero_le _)

open Classical in
/-- The multiplicity of a single physical low mask pays its chosen-high excess weight. -/
theorem actual_low_mask_multiplicity_excess_le {K H T : Finset (Fin n)}
    (hInd : G.IsIndepSet K) :
    ((univ \ H).filter fun l => bareHighMask G H l = T).card *
      ((K ∩ H ∩ T).card - 2) ≤ ∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2) := by
  simpa using actual_low_mask_catalogue_excess_le hInd ({T} : Finset (Finset (Fin n)))

/-- The actual pairs of a saturated chain, with the mask constraint for their
low-good entrants whenever the discarded anchor is a low. -/
structure ActualLowMaskPairing (G : SimpleGraph (Fin n)) (I K H good : Finset (Fin n))
    (pair : Fin n → Finset (Fin n)) : Prop where
  pairs : ∀ l ∈ I \ K, (pair l).card = 2 ∧ pair l ⊆ K \ I ∧ ∀ v ∈ pair l, G.Adj v l
  uniqueAnchor : ∀ v ∈ K \ I, ∃! l : Fin n, l ∈ I \ K ∧ v ∈ pair l
  goodInMask : ∀ l ∈ (I \ K) \ H, pair l ∩ good ⊆ bareHighMask G H l

/-- The actual pairing satisfies the mask constraints for every globally low-good entrant. -/
theorem ordinary_saturated_high_gain_mask_pairing
    {I K H good : Finset (Fin n)} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m)
    (hGain : (K ∩ H).card + ((I ∩ H) \ K).card = (I ∩ H).card + 2 * m)
    (hGood : ∀ v ∈ good, ∀ l ∉ H, G.Adj v l → Bare G v l) :
    ∃ pair : Fin n → Finset (Fin n), ActualLowMaskPairing G I K H good pair := by
  obtain ⟨pair, hPair, hAnchor⟩ := ordinary_saturated_high_gain_pairing hChain hGain
  have hNew := (enlargement_chain_of_saturated_high_gain hChain.toEnlargementChain hGain).2.2
  refine ⟨pair, ⟨hPair, hAnchor, ?_⟩⟩
  intro l hl v hv
  obtain ⟨hlLost, hlLow⟩ := mem_sdiff.mp hl
  obtain ⟨hvPair, hvGood⟩ := mem_inter.mp hv
  obtain ⟨_, hSubset, hAdj⟩ := hPair l hlLost
  have hBare := hGood v hvGood l hlLow (hAdj v hvPair)
  exact mem_bareHighMask.mpr ⟨hNew (hSubset hvPair),
    ⟨hBare.1.symm, fun ⟨u, hul, huv⟩ => hBare.2 ⟨u, huv, hul⟩⟩⟩

/-- An old low with a chosen-high hit supplies its actual discard slot. -/
theorem ActualLowMaskPairing.hit_old_low
    {I K H good : Finset (Fin n)} {pair : Fin n → Finset (Fin n)} {l : Fin n}
    (hPair : ActualLowMaskPairing G I K H good pair) (hInd : G.IsIndepSet K)
    (hl : l ∈ I \ H) (hHit : ((K ∩ H) ∩ bareHighMask G H l).Nonempty) :
    l ∈ (I \ K) \ H ∧ pair l ∩ good ⊆ bareHighMask G H l := by
  have hlLost := old_low_discarded_of_mask_hit hInd hl hHit
  exact ⟨hlLost, hPair.goodInMask l hlLost⟩

open Classical in
/-- For a hit mask, the physical old lows inject into the discarded slots
whose low-good entrants fit that mask. -/
theorem ActualLowMaskPairing.old_hit_mask_card_le_slots
    {I K H good T : Finset (Fin n)} {pair : Fin n → Finset (Fin n)}
    (hPair : ActualLowMaskPairing G I K H good pair) (hInd : G.IsIndepSet K)
    (hHit : ((K ∩ H) ∩ T).Nonempty) :
    ((I \ H).filter fun l => bareHighMask G H l = T).card ≤
      (((I \ K) \ H).filter fun l => pair l ∩ good ⊆ T).card := by
  apply card_le_card
  intro l hl
  obtain ⟨hlOld, hMask⟩ := mem_filter.mp hl
  have hlHit : ((K ∩ H) ∩ bareHighMask G H l).Nonempty := by simpa only [hMask] using hHit
  obtain ⟨hlLost, hFits⟩ := hPair.hit_old_low hInd hlOld hlHit
  exact mem_filter.mpr ⟨hlLost, hMask ▸ hFits⟩

/-- One low-good entrant per discarded-low pair suffices for the converse.
Every unhit old low is then retained. -/
theorem ActualLowMaskPairing.old_low_retained_iff_unhit
    {I K H good : Finset (Fin n)} {pair : Fin n → Finset (Fin n)} {l : Fin n}
    (hPair : ActualLowMaskPairing G I K H good pair) (hInd : G.IsIndepSet K)
    (hOneGood : ∀ u ∈ (I \ K) \ H, (pair u ∩ good).Nonempty)
    (hl : l ∈ I \ H) :
    l ∈ K ↔ Disjoint (K ∩ H) (bareHighMask G H l) := by
  refine ⟨chosen_high_disjoint_bareHighMask hInd, ?_⟩
  intro hDisjoint
  by_contra hlK
  obtain ⟨hlI, hlLow⟩ := mem_sdiff.mp hl
  have hlLost : l ∈ I \ K := mem_sdiff.mpr ⟨hlI, hlK⟩
  have hlDiscarded : l ∈ (I \ K) \ H := mem_sdiff.mpr ⟨hlLost, hlLow⟩
  obtain ⟨v, hv⟩ := hOneGood l hlDiscarded
  have hvMask := hPair.goodInMask l hlDiscarded hv
  have hvK := mem_sdiff.mp ((hPair.pairs l hlLost).2.1 (mem_inter.mp hv).1)
  exact Finset.disjoint_left.mp hDisjoint
    (mem_inter.mpr ⟨hvK.1, (mem_bareHighMask.mp hvMask).1⟩) hvMask

open Classical in
/-- Unhit old lows contribute their mask contacts to saturated highs in the
existing retained-low excess budget. -/
theorem ActualLowMaskPairing.unhit_old_low_mask_excess_le
    {I K H good U : Finset (Fin n)} {pair : Fin n → Finset (Fin n)}
    (hPair : ActualLowMaskPairing G I K H good pair) (hInd : G.IsIndepSet K)
    (hOneGood : ∀ u ∈ (I \ K) \ H, (pair u ∩ good).Nonempty) (hUH : U ⊆ H) :
    let saturated := U.filter fun z => 2 ≤ bareContacts G (K ∩ H) z
    let unhit := (I \ H).filter fun l => Disjoint (K ∩ H) (bareHighMask G H l)
    (∑ z ∈ U, (bareContacts G (K ∩ H) z - 2)) +
      (∑ l ∈ unhit, (saturated ∩ bareHighMask G H l).card) ≤
        ∑ z ∈ U, (bareContacts G K z - 2) := by
  let saturated := U.filter fun z => 2 ≤ bareContacts G (K ∩ H) z
  let unhit := (I \ H).filter fun l => Disjoint (K ∩ H) (bareHighMask G H l)
  have hSubset : unhit ⊆ K \ H := by
    intro l hl
    obtain ⟨hlOld, hlDisjoint⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr
      ⟨(hPair.old_low_retained_iff_unhit hInd hOneGood hlOld).mpr hlDisjoint, (mem_sdiff.mp hlOld).2⟩
  have hSaturated : saturated ⊆ H := (filter_subset _ _).trans hUH
  have hCharge : (∑ l ∈ unhit, (saturated ∩ bareHighMask G H l).card) ≤
      ∑ l ∈ K \ H, bareContacts G saturated l := by
    calc
      _ = ∑ l ∈ unhit, bareContacts G saturated l :=
        sum_congr rfl fun l _ => (bareContacts_high_eq_mask_inter_card hSaturated l).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => Nat.zero_le _)
  exact (Nat.add_le_add_left hCharge _).trans
    (high_saturated_low_excess_bound (G := G) (K := K) (H := H) (U := U))

end Erdos151.Order67
