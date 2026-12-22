import Order67ThirteenHighTwelveElevenTwoFinish

/-! Bare-eleven terminal structure for degree-eleven highs with three or four spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- A bare eleven-row with at least four low spokes is local at rank twelve. -/
theorem rank_twelve_eleven_four_bare_row_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : 4 ≤ spokes G H u) :
    OrdinaryLocal G (bareRow G u) := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hLocal := retained_contacts_local_of_successor_cap huH hB (k := 2) (by omega)
    (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) huJ)
  exact hLocal

open Classical in
/-- If the bare row of an (11,3) high enlarges to twelve, every original
high spoke is retained, exactly two low spokes remain, and every selected
high has seven low spokes. -/
theorem rank_twelve_eleven_three_bare_row_successor_saturation
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    (bareRow G u ∩ H).card = 8 ∧ bareRow G u ∩ H ⊆ J ∧
      bareContacts G (J \ H) u = 2 ∧ ∀ x ∈ J ∩ H, spokes G H x = 7 := by
  let B := bareRow G u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
  have hHigh8 : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hRet : bareContacts G (B \ H) u = 3 := by
    have he : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
  change bareContacts G (B \ H) u - 1 ≤ bareContacts G (J \ H) u at hDrop
  have hJRet : 2 ≤ bareContacts G (J \ H) u := by omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hBudget := thirteen_high_twelve_marked_deficit_budget c hH hAlpha hSpokes hJ hJ12
    (mem_sdiff.mpr ⟨huH, huJ⟩)
  have hJRet2 : bareContacts G (J \ H) u = 2 := by omega
  have hDelta : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 := by omega
  have hAllSeven : ∀ x ∈ J ∩ H, spokes G H x = 7 := by
    intro x hx
    have ht := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hs := hSpokes x (mem_inter.mp hx).2
    omega
  have hLowLost : ((B \ H) \ J).Nonempty := by
    by_contra hn
    have he : (B \ H) \ J = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs := sdiff_eq_empty_iff_subset.mp he
    have hs' : (B \ H).filter (Bare G u) ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      have hxL := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hxL, (mem_sdiff.mp hxL).2⟩, (mem_filter.mp hx).2⟩
    have hc := card_le_card hs'
    change bareContacts G (B \ H) u ≤ bareContacts G (J \ H) u at hc
    omega
  obtain ⟨x, hxLost⟩ := hLowLost
  have hKeep : B ∩ H ⊆ J := by
    intro y hy
    by_contra hyJ
    have hx : x ∈ B \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hxLost).1).1, (mem_sdiff.mp hxLost).2⟩
    have hyH := (mem_inter.mp hy).2
    have hy : y ∈ B \ J := mem_sdiff.mpr ⟨(mem_inter.mp hy).1, hyJ⟩
    have he := (card_le_one.mp hStep.lost) x hx y hy
    have hxLow := (mem_sdiff.mp (mem_sdiff.mp hxLost).1).2
    exact hxLow (he ▸ hyH)
  exact ⟨hHigh8, hKeep, hJRet2, hAllSeven⟩

#print axioms rank_twelve_eleven_four_bare_row_local
#print axioms rank_twelve_eleven_three_bare_row_successor_saturation
end Erdos151.Order67
