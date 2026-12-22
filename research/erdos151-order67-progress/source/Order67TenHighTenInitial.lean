import Order67TenHighThirteenRigidity

/-! The first bare-spoke restrictions at ten highs and ordinary independence ten. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_spokes_at_most_eight (c : Context G H) (hAlpha : G.indepNum = 10)
    (u : Fin 67) : spokes G H u ≤ 8 := by
  by_contra! hLarge
  let B := (lows H).filter (Bare G u)
  obtain ⟨C, hCB, hC9⟩ := exists_subset_card_eq (show 9 ≤ B.card from hLarge)
  have hCL : C ⊆ lows H := hCB.trans (filter_subset _ _)
  have hC := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCB)
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCL
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNot
  have hWidth := step_high_bound (H := H) hStep
  rw [low_inter_empty hCL, card_empty, zero_add] at hWidth
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  have hPart := card_sdiff_add_card_inter I H
  rw [hAlpha] at hCap
  omega

open Classical in
theorem Context.ten_grade_ten_spokes_at_most_five (c : Context G H)
    (hAlpha : G.indepNum = 10) {u : Fin 67} (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 5 := by
  let I := (univ : Finset (Fin 67)).filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hu10
  have hOld (x : Fin 67) (hx : x ∈ I) : Bare G u x := (mem_filter.mp hx).2
  have hLow : (I \ H).card = spokes G H u := by
    change (I \ H).card = ((lows H).filter (Bare G u)).card
    apply congrArg Finset.card
    ext x
    simp [I, lows, and_comm]
  have hCap := c.retained_raw_budget (s := 10) hOld hI (.refl I) (by omega)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hFloor := c.local_rank_floor hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm))
    (by omega) (by omega)
  rw [hI10] at hFloor
  change 63 ≤ effective G I at hFloor
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.ten_eight_spoke_grade (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu8 : spokes G H u = 8) : bareDegree G u = 8 := by
  have hSplit := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) u
  have hParts : spokes G H u + bareContacts G H u = bareDegree G u := by
    simpa [spokes, lows, bareDegree, bareContacts] using hSplit
  by_contra hNot
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (H.filter (Bare G u)).card by
    change 0 < bareContacts G H u
    omega)
  obtain ⟨hvH, huv⟩ := mem_filter.mp hv
  let C := (lows H).filter (Bare G u)
  let J := insert v C
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hvH
  have hJ9 : J.card = 9 := by rw [show J = insert v C from rfl, card_insert_of_notMem hvC, hC8]
  have hOld (x : Fin 67) (hx : x ∈ J) : Bare G u x := by
    rcases mem_insert.mp hx with rfl | hx
    · exact huv
    · exact (mem_filter.mp hx).2
  have hJ : G.IsIndepSet J := (bareNeighbors_independent G univ u).mono
    (coe_subset.mpr (fun x hx => mem_filter.mpr ⟨mem_univ _, hOld x hx⟩))
  have hWidthJ : (J ∩ H).card = 1 := by
    rw [show J ∩ H = {v} from by
      ext x
      simp only [J, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hxH⟩
        · rfl
        · exact ((mem_sdiff.mp (hCL hx)).2 hxH).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hvH⟩]
    simp
  have hBound (x : Fin 67) (_ : x ∈ H) : bareDegree G x ≤ 10 :=
    (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hNotJ : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hCap := c.raw_rank_cap (I := J)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter J H
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotJ
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hWidth := step_high_bound (H := H) hStep
  have hCap := c.retained_raw_budget hOld hI
    (.step hStep.size hStep.lost (.refl I)) (by omega)
    (fun x hx => hBound x (mem_inter.mp hx).2)
  have hFloor := c.local_rank_floor hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm))
    (by omega) (by omega)
  rw [hI10] at hFloor
  change 63 ≤ effective G I at hFloor
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.ten_spoke_plus_grade_cap (c : Context G H) (hAlpha : G.indepNum = 10)
    (u : Fin 67) : bareDegree G u + spokes G H u ≤ 16 := by
  have hEight := c.ten_spokes_at_most_eight hAlpha u
  have hTen := (bare_degree_le_independence_number G u).trans_eq hAlpha
  by_cases hEq : spokes G H u = 8
  · rw [c.ten_eight_spoke_grade hAlpha hEq, hEq]
  by_cases hGrade : bareDegree G u = 10
  · have hFive := c.ten_grade_ten_spokes_at_most_five hAlpha hGrade
    omega
  omega

open Classical in
theorem Context.ten_spoke_plus_grade_equality (c : Context G H)
    (hAlpha : G.indepNum = 10) {u : Fin 67}
    (hEq : bareDegree G u + spokes G H u = 16) : 7 ≤ spokes G H u := by
  have hTen := (bare_degree_le_independence_number G u).trans_eq hAlpha
  by_cases hGrade : bareDegree G u = 10
  · have hFive := c.ten_grade_ten_spokes_at_most_five hAlpha hGrade
    omega
  omega

end

#print axioms Context.ten_spoke_plus_grade_cap
#print axioms Context.ten_spoke_plus_grade_equality

end Erdos151.Order67.TenHighThirteen
