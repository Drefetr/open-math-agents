import Order67ThirteenHighTwelvePurity

/-! First constraints on a degree-eleven high with no low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An independent set containing an (11,0) hub has at most two highs. -/
theorem rank_twelve_eleven_zero_containing_set_width_le_two
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hH : H.card = 13) (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (huI : u ∈ I) : (I ∩ H).card ≤ 2 := by
  classical
  let B := bareRow G u
  have hWidth : (B ∩ H).card = 11 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card ≤ 2 := by
    have hPart := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hH] at hPart
    omega
  have hSub : I ∩ H ⊆ H \ B := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxB : x ∉ B := fun hxB => by
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_sdiff.mpr ⟨hxH, hxB⟩
  exact (card_le_card hSub).trans hOutside

open Classical in
/-- Any eleven-set retaining five spokes omits an (11,0) high. -/
theorem rank_twelve_eleven_retaining_five_omits_eleven_zero
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu0 : spokes G H u = 0)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) v) : u ∉ I := by
  intro huI
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hI hI11 hRet
  have huTerm := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
  omega

open Classical in
theorem rank_twelve_nine_seven_bare_row_local_of_eleven_zero_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (huv : Bare G u v) : OrdinaryLocal G (bareRow G v) := by
  classical
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB9 : B.card = 9 := (bare_row_card v).trans hv9
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hvu⟩
  have huBH : u ∈ B ∩ H := mem_inter.mpr ⟨huB, huH⟩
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
  have hCenter : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    have hEq : B.filter (Bare G v) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  by_contra hNot
  obtain ⟨K, hK, hStep1⟩ := exists_ordinary_enlargement_step hB hNot
  have hK10 : K.card = 10 := by rw [hStep1.size, hB9]
  have hLowDrop1 := low_contacts_drop_at_most_one (H := H) v hStep1
  have hAllDrop1 := low_contacts_drop_at_most_one (H := ∅) v hStep1
  simp only [sdiff_empty] at hAllDrop1
  have hKRet : 6 ≤ bareContacts G (K \ H) v := by omega
  have hKAll : 8 ≤ bareContacts G K v := by omega
  have hChain1 : EnlargementChain B K 1 := .step hStep1.size hStep1.lost (.refl K)
  have hKWidth := enlargement_chain_high_count (H := H) hChain1
  have hKWidth3 : (K ∩ H).card ≤ 3 := by
    by_cases huK : u ∈ K
    · have h := rank_twelve_eleven_zero_containing_set_width_le_two hH huH hu11 hu0 hK huK
      omega
    · have huLost : u ∈ (B ∩ H) \ K := mem_sdiff.mpr ⟨huBH, huK⟩
      have hPos := card_pos.mpr ⟨u, huLost⟩
      omega
  have hKLocal : OrdinaryLocal G K := by
    by_contra hKNot
    obtain ⟨J, hJ, hStep2⟩ := exists_ordinary_enlargement_step hK hKNot
    have hJ11 : J.card = 11 := by rw [hStep2.size, hK10]
    have hLowDrop2 := low_contacts_drop_at_most_one (H := H) v hStep2
    have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) v hStep2
    simp only [sdiff_empty] at hAllDrop2
    have hJRet : 5 ≤ bareContacts G (J \ H) v := by omega
    have hJAll : 7 ≤ bareContacts G J v := by omega
    have huJ := rank_twelve_eleven_retaining_five_omits_eleven_zero c hH hAlpha hSpokes huH hu0 hvH hJ hJ11 hJRet
    have hChain2 : EnlargementChain B J 2 := .step hStep1.size hStep1.lost (.step hStep2.size hStep2.lost (.refl J))
    have hJWidth := enlargement_chain_high_count (H := H) hChain2
    have huLost : u ∈ (B ∩ H) \ J := mem_sdiff.mpr ⟨huBH, huJ⟩
    have hPos := card_pos.mpr ⟨u, huLost⟩
    exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes hvH hJ hJ11
      (by omega) hJRet hJAll
  exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes hvH hK hKLocal hK10
    hKWidth3 hKRet hKAll

open Classical in
/-- An (11,0) hub has no (9,7) high bare neighbor. -/
theorem rank_twelve_eleven_zero_no_nine_seven_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu11 : bareDegree G u = 11)
    (hu0 : spokes G H u = 0) (hvH : v ∈ H) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) (huv : Bare G u v) : False := by
  classical
  let B := bareRow G v
  have hB : G.IsIndepSet B := bare_row_independent v
  have hB9 : B.card = 9 := (bare_row_card v).trans hv9
  have hvB : v ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := rank_twelve_nine_seven_bare_row_local_of_eleven_zero_neighbor
    c hH hAlpha hSpokes huH hu11 hu0 hvH hv9 hv7 huv
  change OrdinaryLocal G B at hLocal
  have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    change (B ∩ H).card + spokes G H v = bareDegree G v at hCut
    omega
  have hHigh := sum_le_sum (s := B ∩ H) (fun x hx =>
    rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCenter : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    have hEq : B.filter (Bare G v) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  have hEx : 7 ≤ ∑ x ∈ univ \ B, (bareContacts G B x - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  omega

open Classical in
/-- Every high bare neighbor of an (11,0) hub has bare degree at most eight. -/
theorem rank_twelve_eleven_zero_neighbor_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H) (hu11 : bareDegree G u = 11)
    (hu0 : spokes G H u = 0) (hvH : v ∈ H) (huv : Bare G u v) : bareDegree G v ≤ 8 := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hvB : v ∈ B := mem_filter.mpr ⟨mem_univ _, huv⟩
  have hWidth : (B ∩ H).card = 11 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 2 := by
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
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  have hs := hSpokes v hvH
  by_contra! hLarge
  have hv9 : bareDegree G v = 9 := by omega
  have hv7 : spokes G H v = 7 := by omega
  exact rank_twelve_eleven_zero_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu0 hvH hv9 hv7 huv

open Classical in
/-- An (11,0) hub has a high bare neighbor with seven low spokes; that
neighbor has bare degree eight. -/
theorem rank_twelve_eleven_zero_has_eight_seven_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0) :
    ∃ v ∈ H, Bare G u v ∧ bareDegree G v = 8 ∧ spokes G H v = 7 := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 11 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hBsub : B ⊆ H := by
    have hEq : B ∩ H = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact inter_eq_left.mp hEq
  have hExists : ∃ v ∈ B, spokes G H v = 7 := by
    by_contra! hNone
    have hEach : ∀ v ∈ B, 1 ≤ 7 - spokes G H v := by
      intro v hv
      have hs := hSpokes v (hBsub hv)
      have hn := hNone v hv
      omega
    by_cases hLocal : OrdinaryLocal G B
    · have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
      have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
      change effective G B + bareContacts G (B \ H) u + ManyHigh.spokeDeficit G H B +
        ManyHigh.markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
      have hDef : ManyHigh.spokeDeficit G H B = B.card + ∑ v ∈ B, (7 - spokes G H v) := by
        unfold ManyHigh.spokeDeficit
        have hEq : B ∩ H = B := inter_eq_left.mpr hBsub
        rw [hEq]
        calc
          _ = ∑ v ∈ B, (1 + (7 - spokes G H v)) := by
            apply sum_congr rfl
            intro v hv
            have hs := hSpokes v (hBsub hv)
            omega
          _ = _ := by rw [sum_add_distrib]; simp
      have hSum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one, hB11] at hSum
      rw [hB11, hH, hWidth, hDef, hB11] at hBudget
      omega
    · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hLocal
      have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
      have hRet : 10 ≤ (B ∩ J).card := by
        have hPart := card_sdiff_add_card_inter B J
        have hLost := hStep.lost
        omega
      have hSub : B ∩ J ⊆ J ∩ H := by
        intro v hv
        exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hBsub (mem_inter.mp hv).1⟩
      have hSome : (H \ J).Nonempty := by
        by_contra hn
        have hEmpty : H \ J = ∅ := not_nonempty_iff_eq_empty.mp hn
        have hHJ := sdiff_eq_empty_iff_subset.mp hEmpty
        have h := card_le_card hHJ
        omega
      obtain ⟨w, hw⟩ := hSome
      have hSlack := thirteen_high_twelve_marked_deficit_budget c hH hAlpha hSpokes hJ hJ12 hw
      have hDelta : (∑ v ∈ J ∩ H, (7 - spokes G H v)) ≤ 2 := by omega
      have hEachRet : ∀ v ∈ B ∩ J, 1 ≤ 7 - spokes G H v := fun v hv => hEach v (mem_inter.mp hv).1
      have hSum := sum_le_sum hEachRet
      rw [sum_const, smul_eq_mul, mul_one] at hSum
      have hSubSum := sum_le_sum_of_subset_of_nonneg (s := B ∩ J) (t := J ∩ H)
        (f := fun v => 7 - spokes G H v) hSub (fun _ _ _ => Nat.zero_le _)
      omega
  obtain ⟨v, hvB, hv7⟩ := hExists
  have hvH := hBsub hvB
  have huv : Bare G u v := (mem_filter.mp hvB).2
  have hvCap := rank_twelve_eleven_zero_neighbor_grade_le_eight c hH hAlpha hSpokes huH hu11 hu0 hvH huv
  have hvHigh : 1 ≤ bareContacts G H v := by
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, hvu⟩⟩
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  exact ⟨v, hvH, huv, by omega, hv7⟩

#print axioms rank_twelve_eleven_zero_has_eight_seven_neighbor
#print axioms rank_twelve_eleven_zero_neighbor_grade_le_eight
#print axioms rank_twelve_eleven_zero_no_nine_seven_neighbor
#print axioms rank_twelve_eleven_zero_containing_set_width_le_two
#print axioms rank_twelve_eleven_retaining_five_omits_eleven_zero
#print axioms rank_twelve_nine_seven_bare_row_local_of_eleven_zero_neighbor
end Erdos151.Order67