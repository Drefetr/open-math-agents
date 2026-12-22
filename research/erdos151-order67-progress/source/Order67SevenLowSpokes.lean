import Order67AtMostFiveHighCommon
import Order67OrdinaryTerminalBudget

/-! A retained-neighborhood argument for seven bare low spokes. -/

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At most ten highs leave enough low vertices to enlarge a bare low seven
inside the low graph. Each anchor loses one ordinary degree unit at its center. -/
theorem bare_low_seven_enlarges_of_at_most_ten_highs {G : SimpleGraph (Fin 67)}
    {H C : Finset (Fin 67)} {u : Fin 67} (hG : G.CliqueFree 4) (hH : H.card ≤ 10)
    (hDegree : ∀ x, G.degree x ≤ 13) (hu : u ∈ H) (hC : C ⊆ univ \ H) (hSize : C.card = 7)
    (hSpokes : ∀ x ∈ C, Bare G u x) :
    enlargesIn G C (univ \ H) := by
  let L := (univ : Finset (Fin 67)) \ H
  have hL : 57 ≤ L.card := by
    have hPart : L.card + H.card = 67 := by
      simpa [L] using card_sdiff_add_card_inter (univ : Finset (Fin 67)) H
    omega
  have hInd : G.IsIndepSet C := (bareNeighbors_independent G L u).mono (coe_subset.mpr fun x hx =>
    mem_filter.mpr ⟨hC hx, hSpokes x hx⟩)
  by_contra hNo
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hInd hC hNo
  have hInc := induced_incidence_bound hInd hC hDom
  have hPrivate : (oneContact G C (L \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hSize] using (sum_le_sum (s := C) fun x hx => fiber_card_le_two hG (hFib x hx))
  have hTerm (x : Fin 67) (hx : x ∈ C) : ordinaryContacts G L x ≤ 12 := by
    have hPositive : 0 < ordinaryContacts G H x :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, (hSpokes x hx).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G H x
    change ordinaryContacts G L x + ordinaryContacts G H x = G.degree x at hSplit
    have := hDegree x
    omega
  have hTotal : (∑ x ∈ C, ordinaryContacts G L x) ≤ 84 := by
    simpa [hSize] using (sum_le_sum (s := C) hTerm)
  change 2 * (L.card - C.card) ≤ (∑ x ∈ C, ordinaryContacts G L x) +
    (oneContact G C (L \ C)).card at hInc
  omega

open Classical in
/-- At ordinary independence nine, a bare low seven would force a nine
with at most two highs while preserving five bare contacts to its center. -/
theorem six_low_spokes_at_independence_nine_of_at_most_ten_highs {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 10) (hAlpha : G.indepNum = 9) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) :
    ∀ u ∈ H, bareContacts G (univ \ H) u ≤ 6 := by
  intro u hu
  by_contra! hBig
  let B := (univ \ H).filter (Bare G u)
  obtain ⟨C, hCB, hC7⟩ := exists_subset_card_eq (show 7 ≤ B.card from hBig)
  have hCL := hCB.trans (filter_subset _ _)
  have hSpokes (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCB hx)).2
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  obtain ⟨J, hJL, hJ, hJSize, hLost⟩ := bare_low_seven_enlarges_of_at_most_ten_highs hG hH hDegree
    hu hCL hC7 hSpokes
  have hRetained (I : Finset (Fin 67)) : 7 - (C \ I).card ≤ bareContacts G I u := by
    have hSub : C ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, hSpokes x (mem_inter.mp hx).1⟩
    have := card_sdiff_add_card_inter C I
    have := card_le_card hSub
    change 7 - (C \ I).card ≤ (I.filter (Bare G u)).card
    omega
  have hJ8 : J.card = 8 := by omega
  have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hu
  have hNonlocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hJ hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    simp only [card_empty, add_zero] at hBudget
    have := hRetained J
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hI9 : I.card = 9 := by have := hStep.size; omega
  have hWidth := step_high_bound (H := H) hStep
  rw [low_inter_empty hJL, card_empty, zero_add] at hWidth
  have hKeep : 5 ≤ bareContacts G I u := by
    have := hRetained I
    have hChain : EnlargementChain C I 2 :=
      .step hJSize hLost (.step hStep.size hStep.lost (.refl I))
    have := (enlargement_chain_bounds hChain).2.1
    omega
  have huI : u ∉ I := by
    intro huI
    have hPos : 0 < (I.filter (Bare G u)).card := by change 0 < bareContacts G I u; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    obtain ⟨hxI, hux⟩ := mem_filter.mp hx
    exact hI huI hxI hux.1.ne hux.1
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hCharge := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap (I := I) hLow
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  omega

#print axioms bare_low_seven_enlarges_of_at_most_ten_highs
#print axioms six_low_spokes_at_independence_nine_of_at_most_ten_highs

end Erdos151.Order67
