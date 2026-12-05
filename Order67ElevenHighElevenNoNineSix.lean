import Order67ElevenHighElevenNoFourSpokeTen

/-! The grade-nine six-spoke exclusion when at most one high has grade ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.eleven_no_grade_nine_six_spokes_of_one_grade_ten (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGradeSpoke : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hTenSpokes : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 4)
    (hOne : (H.filter fun v => bareDegree G v = 10).card ≤ 1)
    (hThree : 3 ≤ (H.filter fun v => spokes G H v = 7).card)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    False := by
  have hSubset : (H.filter fun v => Bare G u v ∧ bareDegree G v = 10) ⊆
      H.filter (fun v => bareDegree G v = 10) := fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have hOneNeighbor := (card_le_card hSubset).trans hOne
  obtain ⟨I, hI, _, hS5, _, hTypes, hA4, hC1, huI, hP8, hExcess⟩ :=
    c.eleven_type_a_ten_profile_of_at_most_one_grade_ten_neighbor hAlpha hGrade hSpokes
      hGradeSpoke hTenSpokes hu hu9 hu6 hOneNeighbor
  let S := I ∩ H
  let O := H \ I
  let A := S.filter fun v => bareDegree G v = 9 ∧ spokes G H v = 6
  let C := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v = 7
  change A.card = 4 at hA4
  change C.card = 1 at hC1
  have huO : u ∈ O := mem_sdiff.mpr ⟨hu, huI⟩
  have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ u, huI⟩
  have hHighCut : O.card + S.card = 11 := c.high_partition I
  have hO6 : O.card = 6 := by
    change S.card = 5 at hS5
    omega
  have hUGrade := bare_grade_spoke_split (G := G) (H := H) u
  have hUHigh : bareContacts G H u = 3 := by omega
  have hTail : (∑ v ∈ (univ \ I).erase u, (bareContacts G I v - 2)) = 0 := by
    have h := sum_erase_add (univ \ I) (fun v => bareContacts G I v - 2) huOut
    omega

  -- The four selected grade-nine highs send three bare high contacts each.
  have hCross : (∑ v ∈ O, bareContacts G A v) = 12 := by
    rw [sum_bareContacts_comm (G := G) O A]
    have hAt (v : Fin 67) (hv : v ∈ A) : bareContacts G O v = 3 := by
      obtain ⟨hvS, hv9, hv6⟩ := mem_filter.mp hv
      have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have hEq : O.filter (Bare G v) = H.filter (Bare G v) := by
        ext w
        constructor
        · exact fun hw => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hw).1).1,
            (mem_filter.mp hw).2⟩
        · intro hw
          obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwH, fun hwI =>
            hI (mem_inter.mp hvS).1 hwI hvw.1.ne hvw.1⟩, hvw⟩
      change (O.filter (Bare G v)).card = 3
      rw [hEq]
      change bareContacts G H v = 3
      omega
    rw [sum_congr rfl hAt]
    simp [hA4]

  -- At least two other omissions have seven spokes and can take only one contact each.
  let E := H.filter fun v => spokes G H v = 7
  let R := E \ I
  have hChosen : E ∩ I = C := by
    ext v
    simp only [E, C, S, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hvH, hv7⟩, hvI⟩
      have hv := hTypes v (mem_inter.mpr ⟨hvI, hvH⟩)
      exact ⟨⟨hvI, hvH⟩, by omega, hv7⟩
    · rintro ⟨⟨hvI, hvH⟩, _, hv7⟩
      exact ⟨⟨hvH, hv7⟩, hvI⟩
  have hCR : R.card + C.card = E.card := by
    have h := card_sdiff_add_card_inter E I
    rw [hChosen] at h
    exact h
  have hR2 : 2 ≤ R.card := by
    change 3 ≤ E.card at hThree
    omega
  have hR : R ⊆ (O.erase u).filter (fun v => spokes G H v = 7) := by
    intro v hv
    obtain ⟨hvSeven, hvI⟩ := mem_sdiff.mp hv
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hvSeven
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hvH, hvI⟩⟩, hv7⟩
    intro h
    rw [h] at hv7
    omega
  have hACut : A ⊆ H := (filter_subset _ _).trans inter_subset_right
  have hAI : A ⊆ I := (filter_subset _ _).trans inter_subset_left
  have hULimit : bareContacts G A u ≤ 3 :=
    (card_le_card (filter_subset_filter _ hACut)).trans hUHigh.le
  have hEach (v : Fin 67) (hv : v ∈ O.erase u) :
      bareContacts G A v + (if spokes G H v = 7 then 1 else 0) ≤ 2 := by
    obtain ⟨hvu, hvO⟩ := mem_erase.mp hv
    obtain ⟨hvH, hvI⟩ := mem_sdiff.mp hvO
    by_cases hv7 : spokes G H v = 7
    · have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have hSum := hGradeSpoke v hvH
      have hSub : bareContacts G A v ≤ bareContacts G H v :=
        card_le_card (filter_subset_filter _ hACut)
      simp [hv7]
      omega
    · have he := single_le_sum (s := (univ \ I).erase u)
        (f := fun w => bareContacts G I w - 2) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨mem_univ v, hvI⟩⟩)
      have hSub : bareContacts G A v ≤ bareContacts G I v :=
        card_le_card (filter_subset_filter _ hAI)
      simp [hv7]
      omega
  have hOthers := sum_le_sum (s := O.erase u) hEach
  rw [sum_add_distrib, ← sum_filter] at hOthers
  simp [Nat.mul_comm] at hOthers
  have hAll := sum_erase_add O (bareContacts G A) huO
  have hOtherCard : (O.erase u).card = 5 := by rw [card_erase_of_mem huO, hO6]
  have hRCut := card_le_card hR
  omega

#print axioms Context.eleven_no_grade_nine_six_spokes_of_one_grade_ten

end Erdos151.Order67.ElevenHighThirteen
