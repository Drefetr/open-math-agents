import Order67ElevenHighTenRetainedDegree
import Order67ElevenHighTenSixGeometry

/-! Retained low neighborhoods exclude grade nine whenever a six-spoke high exists. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem low_bare_contacts_after_enlargement {I J : Finset (Fin 67)} (u : Fin 67)
    (hStep : OrdinaryEnlargementStep G I J) :
    bareContacts G (I \ H) u - 1 ≤ bareContacts G (J \ H) u := by
  let C := (I \ H).filter (Bare G u)
  have hCI : C ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset I) hCI (by simp)
  simp at hKeep
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvC, hvJ⟩ := mem_inter.mp hv
    obtain ⟨hvI, hvBare⟩ := mem_filter.mp hvC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvJ, (mem_sdiff.mp hvI).2⟩, hvBare⟩
  have hCard := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hCard
  change C.card - 1 ≤ bareContacts G (J \ H) u
  omega

open Classical in
theorem center_omitted_of_positive_low_bare_contacts {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hPos : 0 < bareContacts G (I \ H) u) : u ∉ I := by
  intro hu
  change 0 < ((I \ H).filter (Bare G u)).card at hPos
  obtain ⟨v, hv⟩ := card_pos.mp hPos
  obtain ⟨hvLow, hvBare⟩ := mem_filter.mp hv
  exact hI hu (mem_sdiff.mp hvLow).1 hvBare.1.ne hvBare.1

open Classical in
theorem Context.ten_no_ten_width_le_four_retaining_three (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRetain : 3 ≤ bareContacts G (I \ H) u) : False := by
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFour := c.ten_maximum_width_ge_four_of_grade_le_nine hAlpha hGrade hI hI10
  obtain ⟨hTwo, _⟩ := c.ten_retained_three_width_four_profile hAlpha hSpokes hGrade hNoSix
    hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩) (by omega) hRetain
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 <
    ((I ∩ H).filter fun v => bareDegree G v = 9 ∧ spokes G H v = 5).card)
  obtain ⟨hvS, hv9, hv5⟩ := mem_filter.mp hv
  exact hNoFive v (mem_inter.mp hvS).2 hv9 hv5

open Classical in
theorem Context.ten_no_nine_width_le_two_retaining_four (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hRetain : 4 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hGain := step_high_bound (H := H) hStep
    have hKeep := low_bare_contacts_after_enlargement (H := H) u hStep
    exact c.ten_no_ten_width_le_four_retaining_three hAlpha hSpokes hGrade hNoSix hNoFive
      hu hJ (by omega) (by omega) (by omega)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI9] at hFloor
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hFull : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
    (r := 9) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hCut := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.ten_no_low_eight_retaining_five_contacts (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI8 : I.card = 8) (hLow : I ⊆ lows H)
    (hRetain : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huI : u ∉ I := fun h => (mem_sdiff.mp (hLow h)).2 hu
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
      hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hFull : bareContacts G (I \ H) u ≤ bareContacts G I u :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hSize := hStep.size
  have hGain := step_high_bound (H := H) hStep
  rw [low_inter_empty hLow, card_empty] at hGain
  have hKeep := low_bare_contacts_after_enlargement (H := H) u hStep
  exact c.ten_no_nine_width_le_two_retaining_four hAlpha hSpokes hGrade hNoSix hNoFive
    hu hJ (by omega) (by omega) (by omega)

open Classical in
theorem Context.ten_six_spoke_geometry_and_grade_bound (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hNoFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    (hOrdNine : ∀ v ∈ H, bareDegree G v = 9 → G.degree v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    (∀ v ∈ H, bareDegree G v ≤ 8) ∧
      ∃ W ⊆ H.erase u, 8 ≤ W.card ∧
        ∀ v ∈ W, ∀ w ∈ W, v ≠ w → ¬ G.Adj v w →
          16 ≤ ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w := by
  let C := (lows H).filter (Bare G u)
  let X := (H.erase u).filter fun v => ordinaryContacts G C v ≠ 0
  let W := H.erase u \ X
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hContact (I : Finset (Fin 67)) : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC, hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩, hOld x hxC⟩
  have hNo8 (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI8 : I.card = 8)
      (hLow : I ⊆ lows H) (hKeep : 5 ≤ (C ∩ I).card) : False :=
    c.ten_no_low_eight_retaining_five_contacts hAlpha hSpokes hGrade hNoSix hNoFive hu
      hI hI8 hLow (hKeep.trans (hContact I))
  have hNo9 (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
      (hWidth : (I ∩ H).card ≤ 2) (hKeep : 5 ≤ (C ∩ I).card) : False :=
    c.ten_no_nine_width_le_two_retaining_four hAlpha hSpokes hGrade hNoSix hNoFive hu hI hI9
      hWidth ((by decide : 4 ≤ 5).trans (hKeep.trans (hContact I)))
  have hNo10 (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
      (hCI : C ⊆ I) : False := by
    have hKeep := hContact I
    rw [inter_eq_left.mpr hCI, hC6] at hKeep
    have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
    have hCap := (c.ten_retained_rows hAlpha hSpokes hGrade hNoSix hI hI10
      (mem_sdiff.mpr ⟨hu, huI⟩)).1
    omega
  obtain ⟨_, _, hX2, hW8, hXMiss, hWInd, hPair⟩ :=
    c.ten_six_spoke_geometry hu hC hC6 hCL hOld hNo8 hNo9 hNo10
  change X.card ≤ 2 at hX2
  change 8 ≤ W.card at hW8
  change (∀ x ∈ X, ¬ G.Adj u x) at hXMiss
  change (∀ I ⊆ W, G.IsIndepSet I → I.card ≤ 3) at hWInd
  change (∀ v ∈ W, ∀ w ∈ W, v ≠ w → ¬ G.Adj v w →
    16 ≤ ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w) at hPair
  have hUpper (a : Fin 67) (ha : a ∈ H) : ordinaryContacts G (lows H) a ≤ 11 := by
    by_cases ha9 : bareDegree G a = 9
    · exact (c.ten_grade_nine_low_degree_bound hAlpha hSpokes hGrade hNoSix hOrdNine ha ha9).1.trans
        (by decide)
    · have := hGrade a ha
      exact c.ten_lower_grade_low_degree_bound hAlpha hSpokes hGrade hNoSix ha (by omega)
  refine ⟨?_, W, sdiff_subset, hW8, hPair⟩
  intro v hv
  by_contra! hBad
  have hv9 : bareDegree G v = 9 := by have := hGrade v hv; omega
  have hvu : v ≠ u := fun e => hNoSix u hu (e ▸ hv9) hu6
  have hvE : v ∈ H.erase u := mem_erase.mpr ⟨hvu, hv⟩
  by_cases hvX : v ∈ X
  · let N := H.filter (Bare G v)
    have hN5 : 5 ≤ N.card := by
      have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have := hSpokes v hv
      have := hNoSix v hv hv9
      have := hNoFive v hv hv9
      change 5 ≤ bareContacts G H v
      omega
    have hNW : G.IsIndepSet (N ∩ W : Finset (Fin 67)) :=
      (bareNeighbors_independent G univ v).mono (coe_subset.mpr fun x hx =>
        mem_filter.mpr ⟨mem_univ x, (mem_filter.mp (mem_inter.mp hx).1).2⟩)
    have hW3 := hWInd (N ∩ W) inter_subset_right hNW
    have hSub : N ⊆ (N ∩ W) ∪ (X.erase v) := by
      intro x hx
      obtain ⟨hxH, hvx⟩ := mem_filter.mp hx
      have hxu : x ≠ u := fun h => hXMiss v hvX (h ▸ hvx.1.symm)
      by_cases hxX : x ∈ X
      · exact mem_union_right _ (mem_erase.mpr ⟨hvx.1.ne.symm, hxX⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, hxH⟩, hxX⟩⟩)
    have hNCap := (card_le_card hSub).trans (card_union_le _ _)
    rw [card_erase_of_mem hvX] at hNCap
    omega
  · have hvW : v ∈ W := mem_sdiff.mpr ⟨hvE, hvX⟩
    have hLowV := (c.ten_grade_nine_low_degree_bound hAlpha hSpokes hGrade hNoSix hOrdNine
      hv hv9).2 (hNoFive v hv hv9)
    have hBare (w : Fin 67) (hw : w ∈ W.erase v) : Bare G v w := by
      obtain ⟨hwv, hwW⟩ := mem_erase.mp hw
      have hwH := mem_of_mem_erase (mem_sdiff.mp hwW).1
      have hAdj : G.Adj v w := by
        by_contra hNo
        have := hPair v hvW w hwW hwv.symm hNo
        have := hUpper w hwH
        omega
      exact c.ten_grade_nine_high_edges_bare hAlpha hSpokes hv hv9 hwH hAdj
    have hInd : G.IsIndepSet (W.erase v : Finset (Fin 67)) := by
      intro x hx y hy _ hxy
      exact (hBare x hx).2 ⟨y, (hBare y hy).1.symm, hxy.symm⟩
    have hCap := hWInd (W.erase v) (erase_subset _ _) hInd
    rw [card_erase_of_mem hvW] at hCap
    omega

#print axioms Context.ten_no_low_eight_retaining_five_contacts
#print axioms Context.ten_six_spoke_geometry_and_grade_bound

end Erdos151.Order67.ElevenHighThirteen
