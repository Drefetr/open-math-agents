import Order67TwelveHighUpperEightTen

/-! Higher bare degrees and high neighbors of eight-spoke vertices. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.no_twelve_width_six_retaining_six (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 6) (hRetain : 6 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
    have hJWidth := step_high_bound (H := H) hStep
    have hKeep := low_contacts_drop_at_most_one (H := H) u hStep
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hFloor : 95 ≤ effective G J := effective_floor_at_independent_thirteen c.many.no14 hJ hJ13
    have hMark := c.marked_budget hJ (mem_sdiff.mpr ⟨hu, huJ⟩)
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hD : spokeDeficit G H I = 0 := by omega
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 := by
    have hOne := single_le_sum (s := I ∩ H) (f := fun v => 8 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hv
    change _ ≤ spokeDeficit G H I at hOne
    have hvH := (mem_inter.mp hv).2
    have hvCap := c.many.spokesCap v hvH
    exact c.eight_spoke_grade_le_nine hvH (by omega)
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 9) hGrade
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hBelow : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hOne := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
theorem Context.seven_spoke_grade_le_ten (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu7 : spokes G H u = 7) : bareDegree G u ≤ 10 := by
  by_contra! hBig
  have hu11 : bareDegree G u = 11 := by
    have := c.many.grade_add_spokes_le_eighteen c.alpha hu
    omega
  let I := bareRow G u
  have hI : G.IsIndepSet I := bare_row_independent u
  have hI11 : I.card = 11 := (bare_row_card u).trans hu11
  have hWidth : (I ∩ H).card = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (I ∩ H).card + spokes G H u = _ at hCut
    omega
  have hQ : bareContacts G (I \ H) u = 7 := by
    have hOld (v : Fin 67) (hv : v ∈ I \ H) : Bare G u v := (mem_filter.mp (mem_sdiff.mp hv).1).2
    change ((I \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr hOld]
    have := card_sdiff_add_card_inter I H
    omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := hStep.size.trans (by rw [hI11])
    have hJWidth := step_high_bound (H := H) hStep
    have hKeep := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_twelve_width_six_retaining_six hu hJ hJ12 (by omega) (by omega)
  exact c.no_local_eleven_width_four_retaining_seven hu hI hI11 hLocal (by omega) (by omega)

open Classical in
theorem Context.grade_add_spokes_le_seventeen (c : Context G H) {u : Fin 67}
    (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 17 := by
  have hGrade := (bare_degree_le_independence_number G u).trans c.alpha
  have hCap := c.many.spokesCap u hu
  by_cases h13 : bareDegree G u = 13
  · have := c.grade_thirteen_spokes_le_three hu h13
    omega
  · by_cases h12 : bareDegree G u = 12
    · have := c.grade_twelve_spokes_le_five hu h12
      omega
    · by_cases hu8 : spokes G H u = 8
      · have := c.eight_spoke_grade_le_nine hu hu8
        omega
      · by_cases hu7 : spokes G H u = 7
        · have := c.seven_spoke_grade_le_ten hu hu7
          omega
        · omega

open Classical in
theorem Context.grade_twelve_spokes_le_four (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu12 : bareDegree G u = 12) : spokes G H u ≤ 4 := by
  by_contra! hLarge
  have hu5 : spokes G H u = 5 := by have := c.grade_twelve_spokes_le_five hu hu12; omega
  let I := bareRow G u
  let S := I ∩ H
  let W := (H \ I).erase u
  have hI : G.IsIndepSet I := bare_row_independent u
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun h => G.irrefl (hOld u h).1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hI12 : I.card = 12 := (bare_row_card u).trans hu12
  have hS7 : S.card = 7 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = _ at hCut
    omega
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve] at hCut
    change (H \ I).card + S.card = 12 at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem huOut]
    omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
    have hChain : EnlargementChain (bareRow G u) J 1 := .step hStep.size hStep.lost (.refl J)
    have hMark := (c.many.bare_chain_budgets hu hJ hChain (by omega)).1
    have hWidth := step_high_bound (H := H) hStep
    change (J ∩ H).card ≤ S.card + 2 at hWidth
    have hFloor : 95 ≤ effective G J := effective_floor_at_independent_thirteen c.many.no14 hJ hJ13
    rw [c.twelve] at hMark
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := (c.many.bare_chain_budgets (I := I) hu hI (.refl I) (by omega)).1
  rw [c.twelve] at hMark
  change effective G I + (spokes G H u - 0) + spokeDeficit G H I + markedShortage G H I u ≤
    5 * I.card + 2 * 12 + S.card at hMark
  have hEach (v : Fin 67) (hv : v ∈ S) : bareContacts G W v ≤ 2 * (8 - spokes G H v) := by
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    have huv := hOld v hvI
    have hvu : Bare G v u :=
      ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    have hEq : H.filter (Bare G v) = insert u (W.filter (Bare G v)) := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
        by_cases hwu : w = u
        · exact mem_insert.mpr (Or.inl hwu)
        · have hwI : w ∉ I := fun h => hI hvI h hvw.1.ne hvw.1
          exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hwu,
            mem_sdiff.mpr ⟨hwH, hwI⟩⟩, hvw⟩))
      · intro hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨hu, hvu⟩
        · obtain ⟨hwW, hvw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hwW)).1, hvw⟩
    have hPair : bareContacts G H v = bareContacts G W v + 1 := by
      change (H.filter (Bare G v)).card = (W.filter (Bare G v)).card + 1
      rw [hEq, card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)]
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) v
    rw [univ_inter] at hCut
    change spokes G H v + bareContacts G H v = bareDegree G v at hCut
    have hGrade := c.grade_add_spokes_le_seventeen hvH
    have hSpoke := c.many.spokesCap v hvH
    omega
  have hSupply := sum_le_sum hEach
  rw [← mul_sum] at hSupply
  change _ ≤ 2 * spokeDeficit G H I at hSupply
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S, hW4] at hDemand
  change (∑ v ∈ S, bareContacts G W v) + markedShortage G H I u = _ at hDemand
  omega

open Classical in
theorem Context.no_ten_width_two_retaining_eight (c : Context G H) {I : Finset (Fin 67)}
    {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 2) (hRetain : 8 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hIJ⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := hIJ.size.trans (by rw [hI10])
    have hJWidth := step_high_bound (H := H) hIJ
    have hJKeep := low_contacts_drop_at_most_one (H := H) u hIJ
    have hJLocal : OrdinaryLocal G J := by
      by_contra hJNot
      obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNot
      have hK12 : K.card = 12 := hJK.size.trans (by rw [hJ11])
      have hKWidth := step_high_bound (H := H) hJK
      have hKKeep := low_contacts_drop_at_most_one (H := H) u hJK
      exact c.no_twelve_width_six_retaining_six hu hK hK12 (by omega) (by omega)
    exact c.no_local_eleven_width_four_retaining_seven hu hJ hJ11 hJLocal (by omega) (by omega)
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hI10
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 13)
    (fun v _ => (bare_degree_le_independence_number G v).trans c.alpha)
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hBelow : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hOne := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  omega

open Classical in
theorem Context.highs_missing_eight_spokes_adjacent (c : Context G H) {u v w : Fin 67}
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (hw : w ∈ H) (hne : v ≠ w)
    (hMissV : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x)
    (hMissW : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj w x) : G.Adj v w := by
  by_contra hNo
  let C := (lows H).filter (Bare G u)
  let I := insert v (insert w C)
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hInsert := indep_insert_of_misses hC hMissW
  have hI : G.IsIndepSet I := indep_insert_of_misses hInsert (by
    intro x hx hAdj
    rcases mem_insert.mp hx with rfl | hxC
    · exact hNo hAdj
    · exact hMissV x hxC hAdj)
  have hwC : w ∉ C := fun hx => (mem_sdiff.mp (hCL hx)).2 hw
  have hvC : v ∉ C := fun hx => (mem_sdiff.mp (hCL hx)).2 hv
  have hI10 : I.card = 10 := by
    rw [show I = insert v (insert w C) from rfl,
      card_insert_of_notMem (by simp [hne, hvC]), card_insert_of_notMem hwC, hC8]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {v, w} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hxI with rfl | hxC
      · exact mem_insert_of_mem (mem_singleton_self _)
      exact ((mem_sdiff.mp (hCL hxC)).2 hxH).elim
    exact (card_le_card hSub).trans card_le_two
  have hSub : C ⊆ (I \ H).filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hx),
      (mem_sdiff.mp (hCL hx)).2⟩, (mem_filter.mp hx).2⟩
  exact c.no_ten_width_two_retaining_eight hu hI hI10 hWidth
    (show 8 ≤ bareContacts G (I \ H) u from hC8.symm.le.trans (card_le_card hSub))

open Classical in
theorem Context.eight_spoke_bare_high_neighbor_unique (c : Context G H) {u v w : Fin 67}
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (hw : w ∈ H)
    (huv : Bare G u v) (huw : G.Adj u w) : w = v := by
  by_contra hne
  have miss (y : Fin 67) (huy : G.Adj u y) (x : Fin 67)
      (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj y x := fun h =>
    (mem_filter.mp hx).2.2 ⟨y, huy.symm, h⟩
  have hvw := c.highs_missing_eight_spokes_adjacent hu hu8 hv hw (fun h => hne h.symm)
    (miss v huv.1) (miss w huw)
  exact huv.2 ⟨w, huw.symm, hvw.symm⟩

open Classical in
theorem Context.thirteen_impossible_of_spokes_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) : False := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 := hI.card_eq.trans hAlpha
  have hSix := c.thirteen_has_six_eight_spokes hI.isIndepSet hI13
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((I ∩ H).filter (fun v => spokes G H v = 8)).card by omega)
  obtain ⟨hvI, hv8⟩ := mem_filter.mp hv
  have := hSpokes v (mem_inter.mp hvI).2
  omega

#print axioms Context.grade_twelve_spokes_le_four
#print axioms Context.eight_spoke_bare_high_neighbor_unique

end Erdos151.Order67.TwelveHighUpper
