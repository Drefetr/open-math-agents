import Order67ThirteenHighTwelveElevenThreeFour

/-! A (10,6) bare neighbor of an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- The bare ten-row of a (10,6) neighbor of an (11,3) hub is local. -/
theorem rank_twelve_eleven_three_ten_six_neighbor_bare_row_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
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

open Classical in
/-- The other three high bare neighbors of a (10,6) neighbor of an (11,3)
hub are all themselves (10,6). -/
theorem rank_twelve_eleven_three_ten_six_neighbor_three_ten_six_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) :
    let T := (bareRow G q ∩ H).erase u
    T.card = 3 ∧ ∀ x ∈ T, bareDegree G x = 10 ∧ spokes G H x = 6 := by
  let B := bareRow G q
  let S := B ∩ H
  let T := S.erase u
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨z, hqz, huz⟩ => huq.2 ⟨z, huz, hqz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hqu⟩
  have huS : u ∈ S := mem_inter.mpr ⟨huB, huH⟩
  have hS4 : S.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hT3 : T.card = 3 := by change (S.erase u).card = 3; rw [card_erase_of_mem huS, hS4]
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
  have hLocal := rank_twelve_eleven_three_ten_six_neighbor_bare_row_local c hH hAlpha hSpokes
    huH hu11 hu3 hqH huq hq10 hq6
  change OrdinaryLocal G B at hLocal
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨hqH, hqB⟩)
  change effective G B + bareContacts G (B \ H) q + spokeDeficit G H B +
    markedShortage G H B q ≤ 5 * B.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H B = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hB10, hH, hDef] at hBudget
  have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
  change (∑ x ∈ T, (7 - spokes G H x)) + (7 - spokes G H u) = _ at hDeltaSplit
  rw [hu3] at hDeltaSplit
  have hTDelta : (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 := by omega
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hGradeSplit := sum_erase_add S (fun x => bareDegree G x) huS
  change (∑ x ∈ T, bareDegree G x) + bareDegree G u = _ at hGradeSplit
  rw [hu11] at hGradeSplit
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqB⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes
      (mem_inter.mp (mem_of_mem_erase hx)).2
  have hTUpper := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hT3] at hTUpper
  have hSumEq : (∑ x ∈ T, bareDegree G x) = ∑ x ∈ T, (9 + (7 - spokes G H x)) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hT3]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hEach).1 hSumEq
  have hDeltaEach : ∀ x ∈ T, 7 - spokes G H x ≤ 1 := by
    intro x hx
    have hxH := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hs := hSpokes x hxH
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    have he := hPoint x hx
    by_contra! hn
    have hx11 : bareDegree G x = 11 := by omega
    have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
    omega
  have hDeltaAll : (∑ x ∈ T, (7 - spokes G H x)) = ∑ _x ∈ T, (1 : ℕ) := by
    have hs := sum_le_sum hDeltaEach
    rw [sum_const, smul_eq_mul, mul_one, hT3] at hs
    simp [hT3]
    omega
  have hDeltaPoint := (sum_eq_sum_iff_of_le hDeltaEach).1 hDeltaAll
  refine ⟨hT3, ?_⟩
  intro x hx
  have hd := hDeltaPoint x hx
  have hb := hPoint x hx
  have hs := hSpokes x (mem_inter.mp (mem_of_mem_erase hx)).2
  exact ⟨by omega, by omega⟩

open Classical in
/-- A (10,6) neighbor of an (11,3) hub forces an independent triple of
(10,6) highs outside the hub's bare row. -/
theorem rank_twelve_eleven_three_ten_six_neighbor_forces_external_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) :
    ∃ T : Finset (Fin 67), T.card = 3 ∧ G.IsIndepSet T ∧
      T ⊆ (H \ bareRow G u).erase u ∧ ∀ x ∈ T, bareDegree G x = 10 ∧ spokes G H x = 6 := by
  let B := bareRow G u
  let C := bareRow G q
  let T := (C ∩ H).erase u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hC : G.IsIndepSet C := bare_row_independent q
  have hqB : q ∈ B := mem_filter.mpr ⟨mem_univ _, huq⟩
  have hTsubC : T ⊆ C := fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).1
  have hTind : G.IsIndepSet T := fun x hx y hy hxy hAdj => hC (hTsubC hx) (hTsubC hy) hxy hAdj
  have hTsub : T ⊆ (H \ B).erase u := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxCH := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxCH).2
    have hqx := (mem_filter.mp (mem_inter.mp hxCH).1).2.1
    have hxB : x ∉ B := fun hxB => hB hqB hxB hqx.ne hqx
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  have hProfile := rank_twelve_eleven_three_ten_six_neighbor_three_ten_six_highs c hH hAlpha hSpokes
    huH hu11 hu3 hqH huq hq10 hq6
  exact ⟨T, hProfile.1, hTind, hTsub, hProfile.2⟩

#print axioms rank_twelve_eleven_three_ten_six_neighbor_forces_external_triple
#print axioms rank_twelve_eleven_three_ten_six_neighbor_three_ten_six_highs
#print axioms rank_twelve_eleven_three_ten_six_neighbor_bare_row_local
end Erdos151.Order67
