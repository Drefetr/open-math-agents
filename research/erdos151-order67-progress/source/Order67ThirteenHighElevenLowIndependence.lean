import Order67LowNineResidualBudget
import Order67ManyHighUpperGradesLowNine
import Order67ThirteenHighElevenInitialGrades
import Order67ThirteenHighElevenEightBudget

/-! Low independence at most eight at thirteen highs and independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveAnchorFloor (ordinaryNeighbors mem_ordinaryNeighbors)

open Classical in
/-- There is no independent ten-set contained in the low vertices. -/
theorem rank_eleven_no_low_independent_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hIL : I ⊆ lows H) : False := by
  have hZero : (I ∩ H).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_sdiff.mp (hIL (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hJSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hZero] at hWidth
  have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 11)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter J H
  have hEff := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hEff
  have hRank : J.card = 10 ∨ J.card = 11 := by omega
  rcases hRank with h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal h
    omega

open Classical in
/-- Every independent subset of the low vertices has size at most eight. -/
theorem rank_eleven_low_independent_card_le_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨J, hJI, hJ9⟩ := exists_subset_card_eq hLarge
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJL := hJI.trans hIL
  have hMiss := c.low_nine_misses_at_most_eight (by omega : G.indepNum ≤ 13) hJ hJ9 hJL
  have hMissAll : ((univ \ J).filter fun x => (ordinaryNeighbors (G := G) J x).card = 0) ⊆
      ManyHigh.missedHighs G H J := by
    intro x hx
    obtain ⟨hxOut, hxZero⟩ := mem_filter.mp hx
    have hxJ := (mem_sdiff.mp hxOut).2
    have hxNo (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hEdge
      have hMem : a ∈ ordinaryNeighbors (G := G) J x := mem_ordinaryNeighbors.mpr ⟨ha, hEdge⟩
      have := card_pos.mpr ⟨a, hMem⟩
      omega
    have hxH : x ∈ H := by
      by_contra hxL
      have hIns := indep_insert_of_misses hJ hxNo
      have h10 : (insert x J).card = 10 := by rw [card_insert_of_notMem hxJ, hJ9]
      exact rank_eleven_no_low_independent_ten c hAlpha hIns h10
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hxL⟩) hJL)
    exact mem_filter.mpr ⟨hxH, hxNo⟩
  exact low_nine_residue_budget_impossible c.fourFree c.no14 hJ hJ9
    (fun x hx => c.lowGrade x (mem_sdiff.mp (hJL hx)).2) ((card_le_card hMissAll).trans hMiss)

open Classical in
/-- Every low ordinary neighbor of an eight-spoke high is joined by a bare edge. -/
theorem rank_eleven_eight_spoke_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u y : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hu8 : spokes G H u = 8) (hyH : y ∉ H) (huy : G.Adj u y) : Bare G u y := by
  classical
  by_contra hNot
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hyC : y ∉ C := fun h => hNot (mem_filter.mp h).2
  have hCind : G.IsIndepSet C := by simpa [C] using bareNeighbors_independent G (lows H) u
  have hMiss : ∀ z ∈ C, ¬ G.Adj y z := by
    intro z hz hyz
    exact (mem_filter.mp hz).2.2 ⟨y, huy.symm, hyz⟩
  have hI : G.IsIndepSet (insert y C : Finset (Fin 67)) := indep_insert_of_misses hCind hMiss
  have hSub : insert y C ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ _, hyH⟩) (filter_subset _ _)
  have hCard : (insert y C).card = 9 := by rw [card_insert_of_notMem hyC, hC8]
  have h := rank_eleven_low_independent_card_le_eight c hAlpha hI hSub
  omega

open Classical in
/-- A bare-degree-eleven vertex is pure at independence eleven. -/
theorem rank_eleven_grade_eleven_pure
    {G : SimpleGraph (Fin 67)} {u : Fin 67} (hAlpha : G.indepNum = 11)
    (hu11 : bareDegree G u = 11) : ∀ v, G.Adj u v → Bare G u v := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB11 : B.card = 11 := hu11
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  obtain ⟨w, hw, hvw⟩ := hLocal.1 v hvB
  exact (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩

open Classical in
/-- A (10,6) high is pure at independence eleven and thirteen highs. -/
theorem rank_eleven_ten_six_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := ManyHigh.bareRow G u
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hBWidth : (B ∩ H).card = 4 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hLow : bareContacts G (B \ H) u = 6 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes lows
      congr 1
      ext x
      simp only [B, ManyHigh.bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB10]
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ w ∈ B, ¬ G.Adj v w := by
    intro w hw hvw
    exact (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI11 : I.card = 11 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB10]
  have hWidth : (I ∩ H).card ≤ 5 := by
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    have h := card_le_card hSub
    have hb := card_insert_le v (B ∩ H)
    omega
  have hRet : 6 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have hTotal : 9 ≤ bareContacts G I u := by
    have h := card_le_card (filter_subset_filter (Bare G u) (subset_insert v B))
    change bareContacts G B u ≤ bareContacts G I u at h
    omega
  exact thirteen_high_eleven_no_maximum_six_low_spokes c hH hAlpha huH hI hI11 hWidth hRet hTotal

open Classical in
theorem rank_eleven_two_or_more_eights_no_local_ten_three_highs_seven_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u)
    (hMany : 2 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let k := (I ∩ U).card
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hEach : ∀ v ∈ S, bareDegree G v ≤ 11 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change S.card ≤ 3 at hWidth
  have hThree : S.card = 3 := by omega
  have hSum : (∑ v ∈ S, bareDegree G v) = 33 := by omega
  have hAll11 : ∀ v ∈ S, bareDegree G v = 11 := by
    intro v hv
    have hDef : (∑ x ∈ S, (11 - bareDegree G x)) = 0 := by
      have hSumEq : (∑ x ∈ S, (bareDegree G x + (11 - bareDegree G x))) = S.card * 11 := by
        calc
          _ = ∑ _x ∈ S, (11 : ℕ) := by
            apply sum_congr rfl
            intro x hx
            have h := hEach x hx
            omega
          _ = _ := by simp
      rw [sum_add_distrib, hSum, hThree] at hSumEq
      omega
    have hTerm := single_le_sum (s := S) (f := fun x => 11 - bareDegree G x)
      (fun _ _ => Nat.zero_le _) hv
    have hCap := hEach v hv
    omega
  have hk0 : k = 0 := by
    have hEmpty : I ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvU := (mem_inter.mp hv).2
      have hvS : v ∈ S := mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp hvU).1⟩
      have hb := hAll11 v hvS
      have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha (mem_inter.mp hvS).2 hb
      have hs := (mem_filter.mp hvU).2
      omega
    change (I ∩ U).card = 0
    simp [hEmpty]
  have hDelta : 6 ≤ δ := by
    have heach : ∀ v ∈ S, 2 ≤ 7 - spokes G H v := by
      intro v hv
      have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha (mem_inter.mp hv).2 (hAll11 v hv)
      omega
    have h := sum_le_sum heach
    rw [sum_const, smul_eq_mul, hThree] at h
    exact h
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  simp only [hu8, if_pos] at hMark
  change 63 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 + 1 + 2 * k at hMark
  change 2 ≤ U.card at hMany
  omega

open Classical in
/-- At two or more eight-spoke highs, a high missing the spokes of u is
retained in a maximum eleven-set with five highs and six retained spokes. -/
theorem rank_eleven_two_or_more_eights_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 2 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvu : v ≠ u)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧ v ∈ J ∧
      (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 := by
  classical
  let C := (lows H).filter (Bare G u)
  let I := insert v C
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := by simpa [C] using bareNeighbors_independent G (lows H) u
  have hCLow (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hvC : v ∉ C := fun h => hCLow v h hvH
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI9 : I.card = 9 := by dsimp [I]; rw [card_insert_of_notMem hvC, hC8]
  have hWidth : (I ∩ H).card = 1 := by
    have hEq : I ∩ H = {v} := by
      ext x
      simp only [I, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact hx
        · exact (hCLow x hx hxH).elim
      · intro hx
        subst x
        exact ⟨Or.inl rfl, hvH⟩
    rw [hEq, card_singleton]
  have hRet : 8 ≤ bareContacts G (I \ H) u := by
    have hSub : C ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx, hCLow x hx⟩, (mem_filter.mp hx).2⟩
    have hc := card_le_card hSub
    change 8 ≤ ((I \ H).filter (Bare G u)).card
    omega
  have hNot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hHigh := sum_le_sum (s := I ∩ H) (fun x hx =>
      (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha))
    rw [sum_const, smul_eq_mul, hWidth] at hHigh
    have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter I H
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    omega
  obtain ⟨K, hK, hStep1⟩ := exists_ordinary_enlargement_step hI hNot
  have hK10 : K.card = 10 := by rw [hStep1.size, hI9]
  have hDrop1 := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep1
  have hChain1 : EnlargementChain I K 1 := .step hStep1.size hStep1.lost (.refl K)
  have hKWidth := enlargement_chain_high_count (H := H) hChain1
  have hKRet : 7 ≤ bareContacts G (K \ H) u := by omega
  have hKNot : ¬ OrdinaryLocal G K := fun hLocal =>
    rank_eleven_two_or_more_eights_no_local_ten_three_highs_seven_retained c hH hAlpha huH hu8 hK hK10 hLocal
      (by omega) hKRet hMany
  obtain ⟨J, hJ, hStep2⟩ := exists_ordinary_enlargement_step hK hKNot
  have hJ11 : J.card = 11 := by rw [hStep2.size, hK10]
  have hDrop2 := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep2
  have hJRet : 6 ≤ bareContacts G (J \ H) u := by omega
  have hChain2 : EnlargementChain I J 2 := .step hStep1.size hStep1.lost (.step hStep2.size hStep2.lost (.refl J))
  have hJWidth := enlargement_chain_high_count (H := H) hChain2
  have hFive : (J ∩ H).card = 5 := by
    by_contra hNe
    exact rank_eleven_no_max_four_highs_six_retained c hH hAlpha huH hJ hJ11 (by omega) hJRet
  have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain2 (by omega :
    (J ∩ H).card = (I ∩ H).card + 2 * 2)).1
  have hvI : v ∈ I ∩ H := mem_inter.mpr ⟨mem_insert_self v C, hvH⟩
  have hvJ : v ∈ J := hKeep hvI
  have hLowCard : (J \ H).card = 6 := by
    have hc := card_sdiff_add_card_inter J H
    omega
  have hRetUpper : bareContacts G (J \ H) u ≤ 6 := by
    have h := card_le_card (filter_subset (Bare G u) (J \ H))
    change bareContacts G (J \ H) u ≤ (J \ H).card at h
    omega
  exact ⟨J, hJ, hJ11, hvJ, hFive, by omega⟩

open Classical in

theorem rank_eleven_four_eights_no_local_ten_three_highs_seven_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u)
    (hMany : 4 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
  exact rank_eleven_two_or_more_eights_no_local_ten_three_highs_seven_retained
    c hH hAlpha huH hu8 hI hI10 hLocal hWidth hRet (by omega)

open Classical in
theorem rank_eleven_four_eights_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 4 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvu : v ≠ u)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧ v ∈ J ∧
      (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 := by
  exact rank_eleven_two_or_more_eights_missed_high_terminal
    c hH hAlpha (by omega) huH hu8 hvH hvu hMiss

open Classical in
theorem rank_eleven_five_eights_no_local_ten_three_highs_seven_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u)
    (hMany : 5 ≤ (H.filter fun y => spokes G H y = 8).card) : False :=
  rank_eleven_four_eights_no_local_ten_three_highs_seven_retained
    c hH hAlpha huH hu8 hI hI10 hLocal hWidth hRet (by omega)

open Classical in
theorem rank_eleven_five_eights_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 5 ≤ (H.filter fun y => spokes G H y = 8).card)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvu : v ≠ u)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧ v ∈ J ∧
      (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 :=
  rank_eleven_four_eights_missed_high_terminal c hH hAlpha (by omega) huH hu8 hvH hvu hMiss

#print axioms rank_eleven_four_eights_missed_high_terminal
#print axioms rank_eleven_four_eights_no_local_ten_three_highs_seven_retained
#print axioms rank_eleven_five_eights_missed_high_terminal
#print axioms rank_eleven_five_eights_no_local_ten_three_highs_seven_retained

#print axioms rank_eleven_ten_six_pure
#print axioms rank_eleven_eight_spoke_low_purity
#print axioms rank_eleven_grade_eleven_pure
#print axioms rank_eleven_no_low_independent_ten
#print axioms rank_eleven_low_independent_card_le_eight
end Erdos151.Order67
