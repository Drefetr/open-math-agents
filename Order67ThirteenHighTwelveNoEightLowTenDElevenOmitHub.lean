import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain
import Order67ThirteenHighTwelveNoEightLowTenDRowSum

/-! When an eleven successor omits p, it retains at least five old low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_retains_five
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hChain : EnlargementChain (bareRow G d) J 2) (hpJ : p ∉ J) :
    (J ∩ H).card ≤ 6 ∧ 5 ≤ bareContacts G (J \ H) d := by
  let B := bareRow G d
  let L := B \ H
  have hdS := hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 d hd
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hpd : Bare G p d := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hd)).1).2
  have hdp : Bare G d p := ⟨hpd.1.symm, fun ⟨r, hdr, hpr⟩ => hpd.2 ⟨r, hpr, hdr⟩⟩
  have hpB : p ∈ B := mem_filter.mpr ⟨mem_univ _, hdp⟩
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card d).trans hdType.1
  have hB3 : (B ∩ H).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change (B ∩ H).card + spokes G H d = bareDegree G d at hc
    omega
  have hL6 : L.card = 6 := by
    have hc := card_sdiff_add_card_inter B H
    change L.card + (B ∩ H).card = B.card at hc
    omega
  have hpLost : p ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpB, hpH⟩, hpJ⟩
  have hLostPos : 1 ≤ ((B ∩ H) \ J).card := card_pos.mpr ⟨p, hpLost⟩
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((B ∩ H) \ J).card ≤ (B ∩ H).card + 4 at hWidth
  have hBounds := enlargement_chain_bounds hChain
  have hBoundLost : (B \ J).card ≤ 2 := hBounds.2.1
  have hLowLostSub : insert p (L \ J) ⊆ B \ J := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | hx
    . exact mem_sdiff.mpr ⟨hpB, hpJ⟩
    . exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hpNotLow : p ∉ L \ J := by intro hp; exact (mem_sdiff.mp (mem_sdiff.mp hp).1).2 hpH
  have hLostLow := card_le_card hLowLostSub
  rw [card_insert_of_notMem hpNotLow] at hLostLow
  have hLowParts := card_sdiff_add_card_inter L J
  have hKeepSub : L ∩ J ⊆ (J \ H).filter (Bare G d) := by
    intro x hx
    obtain ⟨hxL, hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxB, hxH⟩ := mem_sdiff.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, hxH⟩, (mem_filter.mp hxB).2⟩
  have hKeep := card_le_card hKeepSub
  change (L ∩ J).card ≤ bareContacts G (J \ H) d at hKeep
  exact ⟨by omega, by omega⟩

#print axioms rank_twelve_no_eight_low_ten_d_eleven_omitted_hub_retains_five
end Erdos151.Order67
