import Order67ThirteenHighTwelveElevenThreeTenSix

/-! Locality of a (10,6) row with three shared high bare contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- If a high has at least three bare contacts to the high row of a (10,6)
high, that (10,6) high has a local bare ten-row. -/
theorem rank_twelve_ten_six_three_shared_high_contacts_bare_row_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hqH : q ∈ H) (hqu : u ≠ q) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6)
    (hShared : 3 ≤ bareContacts G (bareRow G q ∩ H) u) : OrdinaryLocal G (bareRow G q) := by
  let B := bareRow G q
  let S := B ∩ H
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hWidth : S.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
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
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  change (B ∩ H).card = 4 at hWidth
  have hJWidth6 : (J ∩ H).card ≤ 6 := by omega
  have hEq := rank_twelve_eleven_six_highs_five_low_nine_total_equality c hH hAlpha hSpokes
    hqH hJ hJ11 hJWidth6 hJRet hJAll
  have hJRet5 : bareContacts G (J \ H) q = 5 := hEq.2.1
  have hLowLost : ((B \ H) \ J).Nonempty := by
    by_contra hn
    have he : (B \ H) \ J = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hs := sdiff_eq_empty_iff_subset.mp he
    have hs' : (B \ H).filter (Bare G q) ⊆ (J \ H).filter (Bare G q) := by
      intro x hx
      have hxL := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs hxL, (mem_sdiff.mp hxL).2⟩, (mem_filter.mp hx).2⟩
    have hc := card_le_card hs'
    change bareContacts G (B \ H) q ≤ bareContacts G (J \ H) q at hc
    omega
  obtain ⟨x, hxLost⟩ := hLowLost
  have hKeep : S ⊆ J := by
    intro y hy
    by_contra hyJ
    have hx : x ∈ B \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hxLost).1).1, (mem_sdiff.mp hxLost).2⟩
    have hyH := (mem_inter.mp hy).2
    have hy : y ∈ B \ J := mem_sdiff.mpr ⟨(mem_inter.mp hy).1, hyJ⟩
    have he := (card_le_one.mp hStep.lost) x hx y hy
    have hxLow := (mem_sdiff.mp (mem_sdiff.mp hxLost).1).2
    exact hxLow (he ▸ hyH)
  have hContacts : 3 ≤ bareContacts G J u := by
    have hs : S.filter (Bare G u) ⊆ J.filter (Bare G u) := filter_subset_filter _ hKeep
    have hc := card_le_card hs
    change bareContacts G S u ≤ bareContacts G J u at hc
    change 3 ≤ bareContacts G S u at hShared
    omega
  have huJ : u ∉ J := by
    intro huJ
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (J.filter (Bare G u)).card by
      change 0 < bareContacts G J u
      omega)
    have hyJ := (mem_filter.mp hy).1
    have huy := (mem_filter.mp hy).2.1
    exact hJ huJ hyJ huy.ne huy
  have hConc := (rank_twelve_eleven_six_highs_terminal_pure_concentrated c hH hAlpha hSpokes
    hqH hJ hJ11 hJWidth6 hJRet hJAll).2.2 u huJ hqu
  omega

open Classical in
/-- A local (10,6) bare ten-row contains a high of bare degree eleven. -/
theorem rank_twelve_local_ten_six_has_eleven_high_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hqH : q ∈ H) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6)
    (hLocal : OrdinaryLocal G (bareRow G q)) :
    ∃ x ∈ bareRow G q ∩ H, bareDegree G x = 11 := by
  let B := bareRow G q
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (B ∩ H).card + spokes G H q = bareDegree G q at hc
    omega
  have hAll : bareContacts G B q = 10 := by
    change (B.filter (Bare G q)).card = 10
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  by_contra! hNone
  have hGrade : ∀ x ∈ B ∩ H, bareDegree G x ≤ 10 := by
    intro x hx
    have hc := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
    have hn := hNone x hx
    omega
  have hFloor : 63 ≤ ElevenHighThirteen.effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 10) hGrade
  have hCards := card_sdiff_add_card_inter B H
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqB⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = ElevenHighThirteen.effective G B + _ at hRaw
  omega

#print axioms rank_twelve_local_ten_six_has_eleven_high_neighbor
#print axioms rank_twelve_ten_six_three_shared_high_contacts_bare_row_local
end Erdos151.Order67
