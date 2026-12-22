import Order67TenHighNineOrdinaryContacts

/-! Excluding bare grade eight with ten highs at independence nine. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.nine_grade_eight_width_ge_four (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) (hU8 : bareDegree G u = 8) :
    4 ≤ ((univ.filter (Bare G u)) ∩ H).card := by
  have hWidth := nine_bare_neighborhood_width (G := G) (H := H) u
  have hSpokes := c.nine_grade_eight_spokes_le_five hAlpha hu hU8
  have hNe := c.nine_grade_eight_bare_width_ne_three hAlpha hU8
  omega

open Classical in
private theorem Context.nine_ordinary_low_cap_before_purity (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) :
    ordinaryContacts G (lows H) u ≤ 6 + 3 * (8 - bareDegree G u) := by
  have hLow := c.highGrade u hu
  have hUp := c.nine_bare_grade_le_eight hAlpha u
  by_cases hEight : bareDegree G u = 8
  · have hWidth := c.nine_grade_eight_width_ge_four hAlpha hu hEight
    have hSplit := nine_bare_neighborhood_width (G := G) (H := H) u
    have hDegree := c.nine_large_grade_ordinary_degree_le_ten hAlpha (u := u) (by omega)
    have hContacts := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
    omega
  · have hContacts := c.nine_ordinary_low_degree_of_grade_six_or_seven hAlpha (u := u) (by omega)
    omega

open Classical in
/-- A grade-eight high with four bare high spokes has no extra ordinary neighbor. -/
theorem Context.nine_grade_eight_width_four_pure (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) (hU8 : bareDegree G u = 8)
    (hWidth4 : ((univ.filter (Bare G u)) ∩ H).card = 4) : ∀ v, G.Adj u v → Bare G u v := by
  intro v huv
  by_contra hNot
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let I := insert v B
  have hB8 : B.card = 8 := hU8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hI : G.IsIndepSet I := indep_insert_of_misses hB (by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩)
  have hI9 : I.card = 9 := by rw [card_insert_of_notMem hvB, hB8]
  have huI : u ∉ I := by simp [I, huB, huv.ne]
  have hR : 8 ≤ bareContacts G I u := by
    rw [← hB8]
    exact bare_contact_card_of_subset (subset_insert v B) (fun x hx => (mem_filter.mp hx).2)
  change (B ∩ H).card = 4 at hWidth4
  by_cases hvH : v ∈ H
  · have hEq : I ∩ H = insert v (B ∩ H) := by
      ext x
      simp only [I, mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hxB, hxH⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxB, hxH⟩
      · rintro (rfl | ⟨hxB, hxH⟩)
        · exact ⟨Or.inl rfl, hvH⟩
        · exact ⟨Or.inr hxB, hxH⟩
    have hWidth : (I ∩ H).card = 5 := by
      rw [hEq, card_insert_of_notMem (fun h => hvB (mem_inter.mp h).1), hWidth4]
    have hLowB : (B \ H).card = 4 := by have := card_sdiff_add_card_inter B H; omega
    have hLowContact : 4 ≤ ordinaryContacts G (I \ H) u := by
      rw [← hLowB]
      apply card_le_card
      intro x hx
      obtain ⟨hxB, hxH⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hxB, hxH⟩, (mem_filter.mp hxB).2.1⟩
    have hAllContact := (le_trans hR (bare_contacts_le_ordinary_contacts (G := G) I u))
    have hNeed := c.nine_high_ordinary_low_contact_lower hAlpha hI hI9 (mem_sdiff.mpr ⟨hu, huI⟩)
      (by omega : 2 ≤ ordinaryContacts G I u)
    have hBare := c.nine_centered_grade_deficit_bound hAlpha hI hI9 huI hR
    have hUpper : (∑ x ∈ I ∩ H, ordinaryContacts G (lows H) x) ≤
        6 * (I ∩ H).card + 3 * ∑ x ∈ I ∩ H, (8 - bareDegree G x) := by
      have h := sum_le_sum (s := I ∩ H)
        (fun x hx => c.nine_ordinary_low_cap_before_purity hAlpha (mem_inter.mp hx).2)
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
      omega
    omega
  · have hSub : I ∩ H ⊆ B ∩ H := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxB
      · exact (hvH hxH).elim
      · exact mem_inter.mpr ⟨hxB, hxH⟩
    have hWidth := card_le_card hSub
    have hBound := c.nine_centered_width_cap hAlpha hI hI9 huI hR
    omega

open Classical in
/-- Ordinary low degree is at most five, eight or eleven at grade eight,
seven or six respectively. -/
theorem Context.nine_ordinary_low_degree_bound (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) :
    ordinaryContacts G (lows H) u ≤ 5 + 3 * (8 - bareDegree G u) := by
  have hLow := c.highGrade u hu
  have hUp := c.nine_bare_grade_le_eight hAlpha u
  by_cases hEight : bareDegree G u = 8
  · have hWidth := c.nine_grade_eight_width_ge_four hAlpha hu hEight
    have hSplit := nine_bare_neighborhood_width (G := G) (H := H) u
    have hContacts := ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) u
    by_cases hFour : ((univ.filter (Bare G u)) ∩ H).card = 4
    · have hPure := c.nine_grade_eight_width_four_pure hAlpha hu hEight hFour
      rw [pure_vertex_degree_eq_bare_degree hPure] at hContacts
      omega
    · have hDegree := c.nine_large_grade_ordinary_degree_le_ten hAlpha (u := u) (by omega)
      omega
  · exact c.nine_ordinary_low_degree_of_grade_six_or_seven hAlpha (by omega)

open Classical in
/-- A maximum nine cannot retain seven bare contacts at an omitted high. -/
theorem Context.nine_seven_bare_contacts_impossible (c : Context G H)
    (hAlpha : G.indepNum = 9) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hR : 7 ≤ bareContacts G I u) : False := by
  have hMaxHigh : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := card_filter_le _ _
  have hCenter := bareContacts_partition (I := I) (H := H) (G := G) u
  have hOrd := bare_contacts_le_ordinary_contacts (G := G) (I \ H) u
  have hOrdCenter := bare_contacts_le_ordinary_contacts (G := G) I u
  have hBare := c.nine_centered_grade_deficit_bound hAlpha hI hI9 (mem_sdiff.mp hu).2
    (le_refl (bareContacts G I u))
  have hNeed := c.nine_high_ordinary_low_contact_lower hAlpha hI hI9 hu
    (by omega : 2 ≤ ordinaryContacts G I u)
  have hUpper : (∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v) ≤
      5 * (I ∩ H).card + 3 * ∑ v ∈ I ∩ H, (8 - bareDegree G v) := by
    have h := sum_le_sum (s := I ∩ H) (fun v hv => c.nine_ordinary_low_degree_bound hAlpha (mem_inter.mp hv).2)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
    omega
  omega

open Classical in
/-- Ten highs at ordinary independence nine have bare grade at most seven. -/
theorem Context.nine_bare_grade_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 9) (u : Fin 67) : bareDegree G u ≤ 7 := by
  by_contra! hLarge
  have hU8 : bareDegree G u = 8 := by have := c.nine_bare_grade_le_eight hAlpha u; omega
  have hu : u ∈ H := by
    by_contra hOut
    have := c.lowGrade u hOut
    omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let K := (univ : Finset (Fin 67)) \ {u}
  have hB8 : B.card = 8 := hU8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBK : B ⊆ K := fun v hv => mem_sdiff.mpr
    ⟨mem_univ _, fun h => (mem_filter.mp hv).2.1.ne (mem_singleton.mp h).symm⟩
  have hNo : ¬ enlargesIn G B K := by
    rintro ⟨I, hIK, hI, hSize, hLost⟩
    have hI9 : I.card = 9 := by omega
    have huI : u ∉ I := fun h => (mem_sdiff.mp (hIK h)).2 (mem_singleton_self _)
    have hPart := card_sdiff_add_card_inter B I
    have hR := bare_contact_card_of_subset (G := G) (u := u) (A := B ∩ I) inter_subset_right
      (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2)
    exact c.nine_seven_bare_contacts_impossible hAlpha hI hI9 (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hB hBK hNo
  have hPrivate := nine_bare_eight_private_count c.degree hB hB8 hBK rfl
    (fun v hv => (mem_filter.mp hv).2.1.symm) hDom
  have hEach (a : Fin 67) (ha : a ∈ B) : (fiber G B (K \ B) a).card ≤ 2 :=
    fiber_card_le_two c.fourFree (hFib a ha)
  have hSum := sum_le_sum (s := B) hEach
  rw [sum_fiber_sizes] at hSum
  have hCap : (oneContact G B (K \ B)).card ≤ 16 := by simpa [hB8] using hSum
  omega

#print axioms Context.nine_grade_eight_width_four_pure
#print axioms Context.nine_bare_grade_le_seven

end
end Erdos151.Order67.TenHighThirteen
