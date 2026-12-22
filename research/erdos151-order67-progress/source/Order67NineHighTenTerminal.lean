import Order67NineHighTenGrades

/-! The terminal rank contradiction at independence ten with nine highs. -/
namespace Erdos151.Order67.NineHighTen

open Finset SimpleGraph
open AtMostFiveHigh (lows spokes step_high_bound)

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A maximum ten has five six-spoke highs and saturates all four omitted highs. -/
theorem Context.maximum_ten_exact_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    (I ∩ H).card = 5 ∧ (∀ v ∈ I ∩ H, spokes G H v = 6) ∧
      (∀ v ∈ H \ I, 2 ≤ bareContacts G (I ∩ H) v) := by
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
  have hBudget := c.maximum_ten_budget (s := 6) hI hI10 hSpokes
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card = 5 := by omega
  have hLowWidth : (I \ H).card = 5 := by omega
  have hOmittedWidth : (H \ I).card = 4 := by omega
  have hCapped := effective_sum_le_capped_high_contacts (H := H) hI
  change _ ≤ (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ I ∩ H, spokes G H v) +
    ∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2 at hCapped
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 25 := by
    have h := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    simpa [hLowWidth] using h
  have hSpokeSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ 30 := by
    have h := sum_le_sum (s := I ∩ H) (fun v hv => hSpokes v (mem_inter.mp hv).2)
    simpa [hWidth] using h
  have hOmittedSum : (∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2) ≤ 8 := by
    have h := sum_le_sum (s := H \ I) (fun v _ => min_le_right (bareContacts G (I ∩ H) v) 2)
    simpa [hOmittedWidth] using h
  refine ⟨hWidth, ?_, ?_⟩
  · intro v hv
    by_contra! hNe
    have hStrict : spokes G H v < 6 := lt_of_le_of_ne (hSpokes v (mem_inter.mp hv).2) hNe
    have h := sum_lt_sum (s := I ∩ H) (fun w hw => hSpokes w (mem_inter.mp hw).2) ⟨v, hv, hStrict⟩
    have hSum : (∑ v ∈ I ∩ H, spokes G H v) < 30 := by simpa [hWidth] using h
    omega
  · intro v hv
    by_contra! hSmall
    have hStrict : min (bareContacts G (I ∩ H) v) 2 < 2 := by omega
    have h := sum_lt_sum (s := H \ I) (fun w _ => min_le_right (bareContacts G (I ∩ H) w) 2)
      ⟨v, hv, hStrict⟩
    have hSum : (∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2) < 8 := by
      simpa [hOmittedWidth] using h
    omega

open Classical in
private theorem Context.exact_ten_has_grade_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    ∃ u ∈ I ∩ H, bareDegree G u = 8 := by
  obtain ⟨hWidth, hSix, hReceive⟩ := c.maximum_ten_exact_profile hSpokes hGrade hI hI10
  by_contra! hNone
  have hPart := c.high_partition I
  have hOmittedWidth : (H \ I).card = 4 := by omega
  have hLower : 8 ≤ ∑ v ∈ H \ I, bareContacts G (I ∩ H) v := by
    have h := sum_le_sum (s := H \ I) hReceive
    simpa [hOmittedWidth] using h
  have hAt (u : Fin 67) (hu : u ∈ I ∩ H) : bareContacts G (H \ I) u ≤ 1 := by
    have hBound := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset (s := H) (t := I)))
    change bareContacts G (H \ I) u ≤ bareContacts G H u at hBound
    have hGradePart := bare_grade_partition (G := G) (H := H) u
    have h6 := hSix u hu
    have h8 := hGrade u
    have hNot8 := hNone u hu
    omega
  have hUpper : (∑ u ∈ I ∩ H, bareContacts G (H \ I) u) ≤ 5 := by
    have h := sum_le_sum (s := I ∩ H) hAt
    simpa [hWidth] using h
  rw [sum_bareContacts_comm] at hUpper
  omega

open Classical in
private theorem Context.grade_eight_cannot_have_only_lower_high_neighbors (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (huSix : spokes G H u = 6) (huEight : bareDegree G u = 8)
    (hNeighbor : ∀ v ∈ H, Bare G u v → bareDegree G v ≤ 7) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := B \ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := huEight
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hC : C = (lows H).filter (Bare G u) := by ext v; simp [C, B, lows]; tauto
  have hC6 : C.card = 6 := by rw [hC]; exact huSix
  have hCL : C ⊆ lows H := by rw [hC]; exact filter_subset _ _
  have hCSub : C ⊆ B := sdiff_subset
  have hCContacts (v : Fin 67) (hv : v ∈ C) : Bare G u v := hOld v (hCSub hv)
  have hBOld : bareContacts G B u = 8 := by
    unfold bareContacts
    rw [filter_true_of_mem hOld, hB8]
  have hBW2 : (B ∩ H).card = 2 := by
    have hPart := card_sdiff_add_card_inter B H
    change (B \ H).card = 6 at hC6
    omega
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hB hLocal
      (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := single_le_sum (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    rw [hBOld] at hCharge
    rw [hB8] at hBudget
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNonlocal
  have hJ9 : J.card = 9 := by have := hStep.size; omega
  have hJWidth : (J ∩ H).card ≤ 4 := by
    have := step_high_bound (H := H) hStep
    omega
  have hKeepB : 7 ≤ (B ∩ J).card := by
    have h := kept_through_step (C := B) hStep
    rw [inter_self, hB8] at h
    omega
  have hKeepC : 5 ≤ (C ∩ J).card := by
    have h := kept_through_step (C := C) hStep
    rw [inter_eq_left.mpr hCSub, hC6] at h
    omega
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNonlocal
    obtain ⟨T, hT, hNext⟩ := exists_ordinary_enlargement_step hJ hNonlocal
    have hT10 : T.card = 10 := by have := hNext.size; omega
    have hTWidth := (c.maximum_ten_exact_profile hSpokes hGrade hT hT10).1
    have hKeep := kept_through_step (C := C) hNext
    obtain ⟨huT, hContact⟩ := retained_low_contacts hCL hCContacts hT (by omega)
    have hCharge := single_le_sum (s := H \ T) (f := fun v => bareContacts G (T \ H) v)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huT⟩)
    have hMark := c.maximum_ten_budget (s := 6) hT hT10 hSpokes
    have hPart := card_sdiff_add_card_inter T H
    have hHighPart := c.high_partition T
    omega
  have huJ : u ∉ J := (retained_low_contacts hCL hCContacts hJ (by omega)).1
  have hJContact : 7 ≤ bareContacts G J u := by
    apply hKeepB.trans
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
  have hCharge := single_le_sum (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hJLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := J) (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter J H
  have hJ4 : (J ∩ H).card = 4 := by omega
  have hNew : (J \ B).card ≤ 2 := by
    have h := card_sdiff_add_card_inter J B
    rw [inter_comm J B] at h
    omega
  obtain ⟨v, hv, hvB⟩ : ∃ v ∈ J ∩ H, v ∈ B := by
    by_contra! hAllNew
    have hSub : J ∩ H ⊆ J \ B := fun v hv =>
      mem_sdiff.mpr ⟨(mem_inter.mp hv).1, hAllNew v hv⟩
    have h := card_le_card hSub
    omega
  have hvGrade := hNeighbor v (mem_inter.mp hv).2 (hOld v hvB)
  have hHighSum : (∑ v ∈ J ∩ H, bareDegree G v) < 32 := by
    have h := sum_lt_sum (s := J ∩ H) (fun v _ => hGrade v) ⟨v, hv, by omega⟩
    simpa [hJ4] using h
  have hLowWidth : (J \ H).card = 5 := by omega
  have hLowSum : (∑ v ∈ J \ H, bareDegree G v) ≤ 25 := by
    have h := sum_le_sum (s := J \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    simpa [hLowWidth] using h
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  have hDiff : J \ (J ∩ H) = J \ H := by ext v; simp
  rw [hDiff] at hSplit
  omega

open Classical in
/-- Exclude independence ten once grade eight cannot be bare to a six-spoke high. -/
theorem Context.terminal_contradiction_of_grade_eight_no_six_spoke_neighbor (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v, bareDegree G v ≤ 8)
    (hNoNeighbor : ∀ u v : Fin 67, u ∈ H → v ∈ H → bareDegree G u = 8 →
      spokes G H v = 6 → ¬ Bare G u v) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.1
  have hI10 : I.card = 10 := hMax.2.trans c.alpha
  obtain ⟨_, hSix, hReceive⟩ := c.maximum_ten_exact_profile hSpokes hGrade hI hI10
  obtain ⟨u, hu, huEight⟩ := c.exact_ten_has_grade_eight hSpokes hGrade hI hI10
  refine c.grade_eight_cannot_have_only_lower_high_neighbors hSpokes hGrade (mem_inter.mp hu).2
    (hSix u hu) huEight ?_
  intro v hv huv
  have hvOut : v ∉ I := fun h => hI (mem_inter.mp hu).1 h huv.1.ne huv.1
  have hContacts := hReceive v (mem_sdiff.mpr ⟨hv, hvOut⟩)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < bareContacts G (I ∩ H) v by omega)
  have hGradeV := hGrade v
  by_contra! hBig
  exact hNoNeighbor v w hv (mem_inter.mp (mem_filter.mp hw).1).2 (by omega)
    (hSix w (mem_filter.mp hw).1) (mem_filter.mp hw).2

#print axioms Context.terminal_contradiction_of_grade_eight_no_six_spoke_neighbor

end
end Erdos151.Order67.NineHighTen
