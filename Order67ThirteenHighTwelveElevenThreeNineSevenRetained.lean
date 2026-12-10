import Order67ThirteenHighTwelveElevenThreeNineSevenProbe

/-! Retained (9,7) probe around an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)
open Classical in
/-- A (9,7) neighbor of an (11,3) hub forces a local ten with four highs,
retaining the hub and at least six low and eight total contacts. -/
theorem rank_twelve_eleven_three_nine_seven_forces_retained_local_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card = 4 ∧ u ∈ I ∧ (bareRow G v ∩ H) ⊆ I ∧ 6 ≤ bareContacts G (I \ H) v ∧ 8 ≤ bareContacts G I v := by
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB9 : B.card = 9 := (bare_row_card v).trans hv9
  have hvB : v ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hRet : bareContacts G (B \ H) v = 7 := by
    have hEq : bareContacts G (B \ H) v = spokes G H v := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    have he : B.filter (Bare G v) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB9]
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter B H
    have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvB⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hB9]
  have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) v hStep
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 6 ≤ bareContacts G (I \ H) v := by omega
  have hIAll : 8 ≤ bareContacts G I v := by omega
  have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep2⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep2.size, hI10]
    have hDrop2 := low_contacts_drop_at_most_one (H := H) v hStep2
    have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) v hStep2
    simp only [sdiff_empty] at hAllDrop2
    have hJRet : 5 ≤ bareContacts G (J \ H) v := by omega
    have hJAll : 7 ≤ bareContacts G J v := by omega
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hJRet
    have huJ : u ∉ J := by
      intro huJ
      have ht := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huJ, huH⟩)
      omega
    have hChain2 : EnlargementChain B J 2 := .step hStep.size hStep.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have huLost : u ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huB, huH⟩, huJ⟩
    have hPos := card_pos.mpr ⟨u, huLost⟩
    exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes
      hvH hJ hJ11 (by omega) hJRet hJAll
  have hFour : (I ∩ H).card = 4 := by
    by_contra hn
    have hh : (I ∩ H).card ≤ 3 := by omega
    exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
      hvH hI hLocal hI10 hh hIRet hIAll
  have huI : u ∈ I := by
    by_contra huI
    have huLost : u ∈ (B ∩ H) \ I := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huB, huH⟩, huI⟩
    have hPos := card_pos.mpr ⟨u, huLost⟩
    omega
  have hKeep : B ∩ H ⊆ I := by
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  exact ⟨I, hI, hLocal, hI10, hFour, huI, hKeep, hIRet, hIAll⟩



open Classical in
/-- A (9,7) bare neighbor of an (11,3) hub forces an independent external
triple containing its other high bare spoke, with grade sum at least 28 and
seven-spoke deficit at most three. -/
theorem rank_twelve_eleven_three_nine_seven_forces_external_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ T : Finset (Fin 67), T.card = 3 ∧ G.IsIndepSet T ∧ T ⊆ (H \ bareRow G u).erase u ∧
      (∀ x ∈ (bareRow G v ∩ H).erase u, x ∈ T) ∧
      28 ≤ ∑ x ∈ T, bareDegree G x ∧ (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 := by
  obtain ⟨I, hI, hLocal, hI10, hIWidth, huI, hKeep, hRet, hTotal⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten c hH hAlpha hSpokes
      huH hu11 hu3 hvH huv hv9 hv7
  let B := bareRow G u
  let T := (I ∩ H).erase u
  have huIH : u ∈ I ∩ H := mem_inter.mpr ⟨huI, huH⟩
  have hT3 : T.card = 3 := by change ((I ∩ H).erase u).card = 3; rw [card_erase_of_mem huIH, hIWidth]
  have hTsubI : T ⊆ I := fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).1
  have hTind : G.IsIndepSet T := fun x hx y hy hxy hAdj => hI (hTsubI hx) (hTsubI hy) hxy hAdj
  have hTsub : T ⊆ (H \ B).erase u := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxIH := mem_of_mem_erase hx
    have hxI := (mem_inter.mp hxIH).1
    have hxH := (mem_inter.mp hxIH).2
    have hxB : x ∉ B := by
      intro hxB
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  have hContains : ∀ x ∈ (bareRow G v ∩ H).erase u, x ∈ T := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxVH := mem_of_mem_erase hx
    exact mem_erase.mpr ⟨hxu, mem_inter.mpr ⟨hKeep hxVH, (mem_inter.mp hxVH).2⟩⟩
  have hBudget := rank_twelve_eleven_three_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu3 hvH hI hLocal hI10 hIWidth huI hRet hTotal
  exact ⟨T, hT3, hTind, hTsub, hContains, hBudget⟩

#print axioms rank_twelve_eleven_three_nine_seven_forces_external_triple
#print axioms rank_twelve_eleven_three_nine_seven_forces_retained_local_ten
end Erdos151.Order67
