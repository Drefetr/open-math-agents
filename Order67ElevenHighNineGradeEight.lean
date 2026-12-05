import Order67ElevenHighNineGradeEightFibers

/-! Excluding bare grade eight with eleven highs at independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TenHighThirteen (nine_bare_neighborhood_width ordinary_low_contacts_add_bare_degree_le)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.nine_ordinary_low_cap_before_grade_eight_purity (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hEightSpokes : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) :
    ordinaryContacts G (lows H) u ≤ 6 + 3 * (8 - bareDegree G u) := by
  have hLow := c.highGrade u hu
  have hUp := hGrade u hu
  by_cases hEight : bareDegree G u = 8
  · have hCap := hEightSpokes u hu hEight
    have hDegree := independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha hEight
    have hContacts := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
    change ordinaryContacts G (lows H) u + bareDegree G u ≤
      spokes G H u + G.degree u at hContacts
    omega
  · have hContacts := c.nine_ordinary_low_degree_of_grade_six_or_seven hAlpha hGrade hSpokes
      (u := u) (by omega)
    omega

open Classical in
private theorem Context.nine_grade_eight_four_spokes_pure (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hEightSpokes : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hU8 : bareDegree G u = 8)
    (hU4 : spokes G H u = 4) : ∀ x, G.Adj u x → Bare G u x := by
  intro x hx
  by_contra hNotBare
  let B := univ.filter (Bare G u)
  let I := insert x B
  have hWidth := nine_bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hWidth
  have hBWidth : (B ∩ H).card = 4 := by omega
  obtain ⟨hI, hI9, huI, hRetain, hWidthMin⟩ :=
    c.nine_grade_eight_nonbare_neighbor_width hAlpha hGrade hU8 hx hNotBare
  change G.IsIndepSet I at hI
  change I.card = 9 at hI9
  change u ∉ I at huI
  change 8 ≤ bareContacts G I u at hRetain
  have hSub : I ∩ H ⊆ insert x (B ∩ H) := by
    intro v hv
    obtain ⟨hv, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hv, hvH⟩)
  have hCard := (card_le_card hSub).trans (card_insert_le x (B ∩ H))
  have hIWidth : (I ∩ H).card = 5 := by change 5 ≤ (I ∩ H).card at hWidthMin; omega
  have hB8 : B.card = 8 := hU8
  have hBPart := card_sdiff_add_card_inter B H
  have hLow : 4 ≤ ordinaryContacts G (I \ H) u := by
    have hSub : B \ H ⊆ (I \ H).filter (G.Adj u) := by
      intro v hv
      obtain ⟨hvB, hvH⟩ := mem_sdiff.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hvB, hvH⟩,
        (mem_filter.mp hvB).2.1⟩
    have hBound : (B \ H).card ≤ ordinaryContacts G (I \ H) u := card_le_card hSub
    omega
  have hNeed := c.nine_high_ordinary_low_contact_lower hAlpha hI hI9
    (mem_sdiff.mpr ⟨hu, huI⟩) (empty_subset _) (by simp) hLow
  have hBare := c.nine_centered_grade_deficit_bound hAlpha hGrade hI hI9 huI hRetain
  have hUpper :
      (∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v) ≤
        6 * (I ∩ H).card + 3 * ∑ v ∈ I ∩ H, (8 - bareDegree G v) := by
    have h := sum_le_sum (s := I ∩ H) (fun v hv =>
      c.nine_ordinary_low_cap_before_grade_eight_purity hAlpha hSpokes hGrade hEightSpokes
        (mem_inter.mp hv).2)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
    omega
  omega

open Classical in
theorem Context.nine_ordinary_low_degree_bound_of_grade_le_eight (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) :
    ordinaryContacts G (lows H) u ≤ 5 + 3 * (8 - bareDegree G u) := by
  have hLow := c.highGrade u hu
  have hUp := hGrade u hu
  by_cases hEight : bareDegree G u = 8
  · have hEightSpokes (v : Fin 67) (hv : v ∈ H) (hv8 : bareDegree G v = 8) :
        spokes G H v ≤ 4 :=
      c.nine_grade_eight_spokes_le_four hAlpha hSpokes hGrade hv hv8
    have hCap := hEightSpokes u hu hEight
    have hContacts := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
    change ordinaryContacts G (lows H) u + bareDegree G u ≤
      spokes G H u + G.degree u at hContacts
    by_cases hFour : spokes G H u = 4
    · have hPure := c.nine_grade_eight_four_spokes_pure hAlpha hSpokes hGrade
        hEightSpokes hu hEight hFour
      rw [pure_vertex_degree_eq_bare_degree hPure] at hContacts
      omega
    · have hDegree := independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha hEight
      omega
  · exact c.nine_ordinary_low_degree_of_grade_six_or_seven hAlpha hGrade hSpokes (by omega)

open Classical in
/-- A maximum nine cannot retain seven bare contacts at an omitted high. -/
theorem Context.nine_seven_bare_contacts_impossible (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hR : 7 ≤ bareContacts G I u) : False := by
  have hMaxHigh : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := card_filter_le _ _
  have hCenter := bareContacts_partition (I := I) (H := H) (G := G) u
  have hOrd := bare_contacts_le_ordinary_contacts (G := G) (I \ H) u
  have hBare := c.nine_centered_grade_deficit_bound hAlpha hGrade hI hI9 (mem_sdiff.mp hu).2
    (le_refl (bareContacts G I u))
  have hNeed := c.nine_high_ordinary_low_contact_lower hAlpha hI hI9 hu
    (empty_subset _) (by simp) hOrd
  have hUpper : (∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v) ≤
      5 * (I ∩ H).card + 3 * ∑ v ∈ I ∩ H, (8 - bareDegree G v) := by
    have h := sum_le_sum (s := I ∩ H) (fun v hv =>
      c.nine_ordinary_low_degree_bound_of_grade_le_eight hAlpha hSpokes hGrade (mem_inter.mp hv).2)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
    omega
  omega

open Classical in
/-- Every high has bare grade at most seven at ordinary independence nine. -/
theorem Context.nine_bare_grade_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≤ 7 := by
  by_contra! hLarge
  have hU8 : bareDegree G u = 8 := by have := hGrade u hu; omega
  let B := univ.filter (Bare G u)
  have hB8 : B.card = 8 := hU8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hLocal : OrdinaryLocal G B := by
    by_contra hNotLocal
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
    have hI9 : I.card = 9 := hStep.size.trans (by omega)
    have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
    obtain ⟨huI, hRetain⟩ := retained_center_contact hOld hI hChain (by omega)
    exact c.nine_seven_bare_contacts_impossible hAlpha hSpokes hGrade hI hI9
      (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hB hLocal
    (empty_subset B) (by simp) (fun v _ => c.degree v)
  have huB : u ∉ B := fun hv => (hOld u hv).1.ne rfl
  have hBare : bareContacts G B u = B.card := by
    change (B.filter (Bare G u)).card = B.card
    rw [filter_eq_self.mpr hOld]
  have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  simp only [hB8] at hBudget
  omega

#print axioms Context.nine_bare_grade_le_seven

end
end Erdos151.Order67.ElevenHighThirteen
