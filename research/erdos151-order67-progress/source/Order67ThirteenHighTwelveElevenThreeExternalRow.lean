import Order67ThirteenHighTwelveElevenThreeLocalTen

/-! Local (10,6) neighbors of grade-eleven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)
open Classical in
/-- The bare ten-row of a (10,6) neighbor of an grade-eleven hub is local. -/
theorem rank_twelve_eleven_ten_six_neighbor_bare_row_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u ≤ 4)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) : OrdinaryLocal G (bareRow G q) := by
  let B := bareRow G q
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨z, hqz, huz⟩ => huq.2 ⟨z, huz, hqz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hqu⟩
  have hWidth : (B ∩ H).card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (B ∩ H).card + spokes G H q = bareDegree G q at hc
    omega
  have hRet : bareContacts G (B \ H) q = 6 := by
    have he : bareContacts G (B \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B q = 10 := by
    change (B.filter (Bare G q)).card = 10
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  change bareContacts G (B \ H) q - 1 ≤ bareContacts G (J \ H) q at hDrop
  change bareContacts G B q - 1 ≤ bareContacts G J q at hAllDrop
  have hJRet : 5 ≤ bareContacts G (J \ H) q := by omega
  have hJAll : 9 ≤ bareContacts G J q := by omega
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hqH hJ hJ11 hJRet
  have huJ : u ∉ J := by
    intro huJ
    have ht := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huJ, huH⟩)
    omega
  have huLost : u ∈ B \ J := mem_sdiff.mpr ⟨huB, huJ⟩
  have hKeepLow : B \ H ⊆ J \ H := by
    intro x hx
    have hxB := (mem_sdiff.mp hx).1
    have hxH := (mem_sdiff.mp hx).2
    have hxJ : x ∈ J := by
      by_contra hxJ
      have hxLost : x ∈ B \ J := mem_sdiff.mpr ⟨hxB, hxJ⟩
      have he := (card_le_one.mp hStep.lost) x hxLost u huLost
      exact hxH (he ▸ huH)
    exact mem_sdiff.mpr ⟨hxJ, hxH⟩
  have hRet6 : 6 ≤ bareContacts G (J \ H) q := by
    have hs : (B \ H).filter (Bare G q) ⊆ (J \ H).filter (Bare G q) := filter_subset_filter _ hKeepLow
    have hc := card_le_card hs
    change bareContacts G (B \ H) q ≤ bareContacts G (J \ H) q at hc
    omega
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  have huBH : u ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huB, huH⟩, huJ⟩
  have hPos := card_pos.mpr ⟨u, huBH⟩
  exact rank_twelve_no_eleven_five_highs_six_low_eight_total c hH hAlpha hSpokes
    hqH hJ hJ11 (by omega) hRet6 (by omega)


#print axioms rank_twelve_eleven_ten_six_neighbor_bare_row_local
end Erdos151.Order67
