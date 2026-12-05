import Order67TenHighTenInitial

/-! The eight-spoke equality contradicts the required selected spoke sum. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_spokes_at_most_seven (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    have hCap := c.ten_spokes_at_most_eight hAlpha u
    change 7 < C.card at hLarge
    change C.card ≤ 8 at hCap
    omega
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hGrade (v : Fin 67) (_ : v ∈ H) : bareDegree G v ≤ 10 :=
    (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hNotC : ¬ OrdinaryLocal G C := by
    intro hLocal
    obtain ⟨huC, hCount⟩ := retained_center_contact hOld hC (.refl C) (by omega)
    have hCharge := single_le_sum (s := univ \ C) (f := fun z => bareContacts G C z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
      hC hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
    rw [hC8] at hBudget hCount
    omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hNotC
  have hChain1 : EnlargementChain C J 1 := .step hStep1.size hStep1.lost (.refl J)
  have hJ9 : J.card = 9 := by have := hStep1.size; omega
  have hJWidth := low_chain_high_bound hCL hChain1
  have hJPart := card_sdiff_add_card_inter J H
  have hNotJ : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal hJ9
    change 52 ≤ effective G J at hFloor
    have hRaw := c.retained_raw_budget (s := 10) hOld hJ hChain1 (by omega)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    omega
  obtain ⟨I, hI, hStep2⟩ := exists_ordinary_enlargement_step hJ hNotJ
  have hChain : EnlargementChain C I 2 :=
    .step hStep1.size hStep1.lost (.step hStep2.size hStep2.lost (.refl I))
  have hI10 : I.card = 10 := by have := hStep2.size; omega
  have hWidth := low_chain_high_bound hCL hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_center_contact hOld hI hChain (by omega)
  have hKeep : 6 ≤ bareContacts G (I \ H) u := by
    have hBounds := enlargement_chain_bounds hChain
    have hRemain := card_sdiff_add_card_inter C I
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := fun v hv => by
      obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
    have hCount := card_le_card hSub
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at hCount
    omega
  have hFloor := c.local_rank_floor hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm))
    (by omega) (by omega)
  rw [hI10] at hFloor
  change 63 ≤ effective G I at hFloor
  have hMarked := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hExcess := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hCombined := sum_le_sum (s := I ∩ H) (g := fun _ => 16)
    (fun v _ => c.ten_spoke_plus_grade_cap hAlpha v)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hCombined
  have hWidth4 : (I ∩ H).card = 4 := by omega
  have hSum27 : (∑ v ∈ I ∩ H, spokes G H v) = 27 := by omega
  have hCombined64 :
      (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) = 64 := by
    rw [sum_add_distrib]
    omega
  have hSeven (v : Fin 67) (hv : v ∈ I ∩ H) : 7 ≤ spokes G H v := by
    apply c.ten_spoke_plus_grade_equality hAlpha
    by_contra! hNot
    have hPoint := c.ten_spoke_plus_grade_cap hAlpha v
    have hRest := sum_le_sum (s := (I ∩ H).erase v) (g := fun _ => 16)
      (fun w _ => c.ten_spoke_plus_grade_cap hAlpha w)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hWidth4] at hRest
    have hErase := sum_erase_add (I ∩ H) (fun w => bareDegree G w + spokes G H w) hv
    omega
  have hAtLeast := sum_le_sum (s := I ∩ H) (f := fun _ => 7) hSeven
  rw [sum_const, smul_eq_mul, hWidth4] at hAtLeast
  omega

end

#print axioms Context.ten_spokes_at_most_seven

end Erdos151.Order67.TenHighThirteen
