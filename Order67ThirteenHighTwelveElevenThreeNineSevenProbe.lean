import Order67ThirteenHighTwelveElevenThreeNoTenSix

/-! Probing a (9,7) neighbor of an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)
open Classical in
/-- A (9,7) neighbor of an (11,3) hub forces a local ten with four highs,
retaining the hub and at least six low and eight total contacts. -/
theorem rank_twelve_eleven_three_nine_seven_forces_local_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card = 4 ∧ u ∈ I ∧ 6 ≤ bareContacts G (I \ H) v ∧ 8 ≤ bareContacts G I v := by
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
  exact ⟨I, hI, hLocal, hI10, hFour, huI, hIRet, hIAll⟩


open Classical in
/-- The three non-hub highs in the forced local ten have grade sum at least
28 and total seven-spoke deficit at most three. -/
theorem rank_twelve_eleven_three_local_ten_other_highs_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card = 4) (huI : u ∈ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) :
    28 ≤ ∑ x ∈ (I ∩ H).erase u, bareDegree G x ∧
      (∑ x ∈ (I ∩ H).erase u, (7 - spokes G H x)) ≤ 3 := by
  let S := I ∩ H
  have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  rw [hI10, hH, hDef] at hBudget
  have hHighSplit := sum_erase_add S (fun x => bareDegree G x) huS
  have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
  simp only [hu11, hu3] at hHighSplit hDeltaSplit
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hCenter := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  change S.card = 4 at hWidth
  rw [hI10] at hCards
  change 28 ≤ ∑ x ∈ S.erase u, bareDegree G x ∧ (∑ x ∈ S.erase u, (7 - spokes G H x)) ≤ 3
  omega



#print axioms rank_twelve_eleven_three_nine_seven_forces_local_ten
#print axioms rank_twelve_eleven_three_local_ten_other_highs_budget
end Erdos151.Order67
