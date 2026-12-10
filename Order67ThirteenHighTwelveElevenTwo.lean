import Order67ThirteenHighTwelveElevenOne

/-! High-neighbor constraints for a rank-twelve (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- Every high bare neighbor of an (11,2) hub has at most four high bare contacts. -/
theorem rank_twelve_eleven_two_neighbor_high_contacts_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (hH : H.card = 13) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (huv : Bare G u v) : bareContacts G H v ≤ 4 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, huv⟩
  have hWidth : (B ∩ H).card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 4 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    omega
  have hSub : H.filter (Bare G v) ⊆ H \ B := by
    intro x hx
    have hvx := (mem_filter.mp hx).2.1
    have hxB : x ∉ B := fun hxB => hB hvB hxB hvx.ne hvx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H v ≤ (H \ B).card at hHigh
  omega

open Classical in
/-- Such a neighbor has grade at most ten; grade ten forces profile (10,6). -/
theorem rank_twelve_eleven_two_neighbor_grade_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) :
    bareDegree G v ≤ 10 ∧ (bareDegree G v = 10 → spokes G H v = 6 ∧ bareContacts G H v = 4) := by
  have hh := rank_twelve_eleven_two_neighbor_high_contacts_le_four hH hu11 hu2 huv
  have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
  have hs := hSpokes v hvH
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  have hn11 : bareDegree G v ≠ 11 := by
    intro hv11
    have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH hv11
    omega
  refine ⟨by omega, ?_⟩
  intro hv10
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH hv10
  omega

open Classical in
/-- A local ten retaining six low and ten total contacts with at most four highs
cannot select an (11,2) high. -/
theorem rank_twelve_eleven_two_omitted_from_local_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 10 ≤ bareContacts G I v) : u ∉ I := by
  intro huI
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
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 7 := by omega
  have hEach : ∀ x ∈ S.erase u, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp (mem_of_mem_erase hx)).2
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hHighSplit := sum_erase_add S (fun x => bareDegree G x) huS
  have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
  have hSize : (S.erase u).card + 1 = S.card := card_erase_add_one huS
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hCenter := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  change S.card ≤ 4 at hWidth
  simp only [hu11, hu2] at hHighSplit hDeltaSplit
  rw [hI10] at hCards
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

open Classical in
/-- No (11,2) hub has a high bare neighbor of profile (10,6). -/
theorem rank_twelve_eleven_two_no_ten_six_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv10 : bareDegree G v = 10)
    (hv6 : spokes G H v = 6) : False := by
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB10 : B.card = 10 := (bare_row_card v).trans hv10
  have hvB : v ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have hWidth : (B ∩ H).card = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hRet : bareContacts G (B \ H) v = 6 := by
    have hEq : bareContacts G (B \ H) v = spokes G H v := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B v = 10 := by
    change (B.filter (Bare G v)).card = 10
    have he : B.filter (Bare G v) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
    have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
    have hAllDrop := low_contacts_drop_at_most_one (H := ∅) v hStep
    simp only [sdiff_empty] at hAllDrop
    have hJRet : 5 ≤ bareContacts G (J \ H) v := by omega
    have hJAll : 9 ≤ bareContacts G J v := by omega
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hJRet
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
    have hRet6 : 6 ≤ bareContacts G (J \ H) v := by
      have hs : (B \ H).filter (Bare G v) ⊆ (J \ H).filter (Bare G v) :=
        filter_subset_filter _ hKeepLow
      have hc := card_le_card hs
      change bareContacts G (B \ H) v ≤ bareContacts G (J \ H) v at hc
      omega
    have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    have huBH : u ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huB, huH⟩, huJ⟩
    have hPos := card_pos.mpr ⟨u, huBH⟩
    exact rank_twelve_no_eleven_five_highs_six_low_eight_total c hH hAlpha hSpokes
      hvH hJ hJ11 (by omega) hRet6 (by omega)
  exact rank_twelve_eleven_two_omitted_from_local_ten c hH hAlpha hSpokes huH hu11 hu2
    hvH hB hLocal hB10 (by omega) (by omega) (by omega) huB

open Classical in
/-- Every high bare neighbor of an (11,2) hub has grade at most nine. -/
theorem rank_twelve_eleven_two_neighbor_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) : bareDegree G v ≤ 9 := by
  obtain ⟨hCap, hType⟩ := rank_twelve_eleven_two_neighbor_grade_profile c hH hAlpha hSpokes hu11 hu2 hvH huv
  by_contra! h
  have hv10 : bareDegree G v = 10 := by omega
  have hv6 := (hType hv10).1
  exact rank_twelve_eleven_two_no_ten_six_neighbor c hH hAlpha hSpokes huH hu11 hu2 hvH huv hv10 hv6

open Classical in
/-- A (9,7) neighbor of an (11,2) hub forces a local ten with four highs,
retaining the hub and at least six low and eight total contacts. -/
theorem rank_twelve_eleven_two_nine_seven_forces_local_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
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
28 and total seven-spoke deficit at most two. -/
theorem rank_twelve_eleven_two_local_ten_other_highs_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card = 4) (huI : u ∈ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) :
    28 ≤ ∑ x ∈ (I ∩ H).erase u, bareDegree G x ∧
      (∑ x ∈ (I ∩ H).erase u, (7 - spokes G H x)) ≤ 2 := by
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
  simp only [hu11, hu2] at hHighSplit hDeltaSplit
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
  change 28 ≤ ∑ x ∈ S.erase u, bareDegree G x ∧ (∑ x ∈ S.erase u, (7 - spokes G H x)) ≤ 2
  omega

#print axioms rank_twelve_eleven_two_local_ten_other_highs_budget
#print axioms rank_twelve_eleven_two_nine_seven_forces_local_ten
#print axioms rank_twelve_eleven_two_neighbor_grade_le_nine
#print axioms rank_twelve_eleven_two_no_ten_six_neighbor
#print axioms rank_twelve_eleven_two_omitted_from_local_ten
#print axioms rank_twelve_eleven_two_neighbor_high_contacts_le_four
#print axioms rank_twelve_eleven_two_neighbor_grade_profile
end Erdos151.Order67
