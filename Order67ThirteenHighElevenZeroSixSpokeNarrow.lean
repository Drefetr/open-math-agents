import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! A narrow independent start with five retained low spokes has no local terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_six_spoke_narrow_retained_start_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRet : 15 ≤ bareContacts G I u + I.card)
    (hLow : 5 ≤ bareContacts G (I \ H) u) : False := by
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSizeJ,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidthJ := enlargement_chain_high_count (H := H) hChain
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have retain (X : Finset (Fin 67)) (hXI : X ⊆ I) : X.card ≤ (X ∩ J).card + m := by
    have hh := (card_le_card (sdiff_subset_sdiff_left J hXI)).trans hLost
    have hp := card_inter_add_card_sdiff X J
    omega
  let R := I.filter (Bare G u)
  let L := (I \ H).filter (Bare G u)
  have hRsub : R ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hLsub : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxLo,hxBare⟩ := mem_filter.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxLo).2⟩,hxBare⟩
  have hRetJ := (retain R (filter_subset _ _)).trans (Nat.add_le_add_right (card_le_card hRsub) m)
  change bareContacts G I u ≤ bareContacts G J u + m at hRetJ
  have hLowJ := (retain L ((filter_subset _ _).trans sdiff_subset)).trans
    (Nat.add_le_add_right (card_le_card hLsub) m)
  change bareContacts G (I \ H) u ≤ bareContacts G (J \ H) u + m at hLowJ
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 10) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi
  have hPart := card_sdiff_add_card_inter J H
  have hb := c.raw_partition_bound J
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hc := rank_eleven_six_spoke_maximum_eleven_retention_cost c hH hAlpha hSp hDef
      (mem_sdiff.mpr ⟨hu,huJ⟩) hJ h11
    omega

#print axioms rank_eleven_six_spoke_narrow_retained_start_impossible
end Erdos151.Order67
