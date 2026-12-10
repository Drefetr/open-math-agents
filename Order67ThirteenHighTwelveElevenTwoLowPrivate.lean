import Order67ThirteenHighTwelveElevenTwoNearElevenFour

/-! Narrow ten and nine exclusions for an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
/-- A ten of width at most three retaining five low leaf contacts is local. -/
theorem rank_twelve_eleven_two_ten_width_three_retaining_five_local
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 3)
    (hRet : 5 ≤ bareContacts G (I \ H) v) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
  have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidthJ := enlargement_chain_high_count (H := H) hChain
  exact rank_twelve_eleven_two_leaf_no_eleven_width_five_retaining_four c hH hAlpha hSpokes
    huH hu11 hu2 hvH huv hv8 hv7 hJ hJ11 (by omega) (by omega)

open Classical in
/-- A ten retaining five lows of a bare neighbor of the (11,2) hub cannot
select that hub when it has at most three highs. -/
theorem rank_twelve_eleven_two_no_ten_width_three_retaining_five_with_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (huI : u ∈ I) (hRet : 5 ≤ bareContacts G (I \ H) v) : False := by
  let S := I ∩ H
  have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal := rank_twelve_eleven_two_ten_width_three_retaining_five_local c hH hAlpha hSpokes
    huH hu11 hu2 hvH huv hv8 hv7 hI hI10 hWidth hRet
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + S.card at hBudget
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
  rw [hI10, hH, hDef] at hBudget
  let D := (S.erase u).filter (fun x => bareDegree G x = 11)
  have hEach : ∀ x ∈ S.erase u, bareDegree G x + (if bareDegree G x = 11 then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    have hxH := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hb := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes hxH
    by_cases hx11 : bareDegree G x = 11
    · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
      simp only [hx11, ite_true]
      omega
    · simp only [hx11, ite_false, add_zero]
      exact hb
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  change (∑ x ∈ S.erase u, bareDegree G x) + D.card ≤ (S.erase u).card * 9 +
    ∑ x ∈ S.erase u, (7 - spokes G H x) at hHigh
  have hHighSplit := sum_erase_add S (fun x => bareDegree G x) huS
  have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
  simp only [hu11, hu2] at hHighSplit hDeltaSplit
  have hSize : (S.erase u).card + 1 = S.card := card_erase_add_one huS
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  rw [hI10] at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have hOne : 1 ≤ bareContacts G (I ∩ H) v := card_pos.mpr ⟨u, mem_filter.mpr ⟨huS, hvu⟩⟩
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  change S.card ≤ 3 at hWidth
  have hD0 : D.card = 0 := by omega
  have hRest : ∀ x ∈ S.erase u, bareDegree G x ≤ 10 := by
    intro x hx
    have hxH := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    by_contra! hn
    have hx11 : bareDegree G x = 11 := by omega
    have hxD : x ∈ D := mem_filter.mpr ⟨hx, hx11⟩
    have hp := card_pos.mpr ⟨x, hxD⟩
    omega
  have hRestSum := sum_le_sum hRest
  rw [sum_const, smul_eq_mul] at hRestSum
  omega


open Classical in
/-- A nine containing the (11,2) hub as its only high cannot retain six
low bare neighbors of a high bare neighbor. -/
theorem rank_twelve_eleven_two_no_nine_width_one_retaining_six_with_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 1) (huI : u ∈ I) (hRet : 6 ≤ bareContacts G (I \ H) v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
    have hJRet : 5 ≤ bareContacts G (J \ H) v := by omega
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    by_cases huJ : u ∈ J
    · exact rank_twelve_eleven_two_no_ten_width_three_retaining_five_with_hub c hH hAlpha hSpokes
        huH hu11 hu2 hvH huv hv8 hv7 hJ hJ10 (by omega) huJ hJRet
    · have huLost : u ∈ (I ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huI, huH⟩, huJ⟩
      have hPos := card_pos.mpr ⟨u, huLost⟩
      have hJWidth2 : (J ∩ H).card ≤ 2 := by omega
      have hJLocal := rank_twelve_eleven_two_ten_width_three_retaining_five_local c hH hAlpha hSpokes
        huH hu11 hu2 hvH huv hv8 hv7 hJ hJ10 (by omega) hJRet
      have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
      have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 11)
        (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
      have hCards := card_sdiff_add_card_inter J H
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
      omega
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
    (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
  have hCards := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega


#print axioms rank_twelve_eleven_two_no_nine_width_one_retaining_six_with_hub
#print axioms rank_twelve_eleven_two_no_ten_width_three_retaining_five_with_hub
#print axioms rank_twelve_eleven_two_ten_width_three_retaining_five_local
end Erdos151.Order67
