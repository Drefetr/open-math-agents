import Order67ElevenHighTwelveAfterEight
import Order67ElevenHighTwelveSmallEightAfterIsolation
import Order67ElevenHighTwelveSmallEightGrades
import Order67ElevenHighTwelveSmallEightIsolation
import Order67ElevenHighTwelveSmallEightNine
import Order67ElevenHighTwelveSmallEightTenNine
import Order67ElevenHighTwelveSmallEightTerminal

/-! Complete the branch with at most six eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.non_eight_spoke_isolated_raw_marked_cap (c : Context G H)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 16)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I)
    (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :
    let A := H.filter fun v => spokes G H v = 8
    2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
      2 * (A.card - (I ∩ A).card) ≤ 10 * I.card + 22 + 4 * (I ∩ H).card := by
  let A := H.filter fun v => spokes G H v = 8
  let S := I ∩ H
  have hMark := c.non_eight_spoke_isolated_spoke_sum_cap hIsolated hI hu huNot
  change effective G I + bareContacts G (I \ H) u + 2 * (A.card - (I ∩ A).card) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hSel := sum_le_sum (s := S) fun v hv => hGrade v (mem_inter.mp hv).2
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSel
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + S.card = 11 := c.high_partition I
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
    2 * (A.card - (I ∩ A).card) ≤ 10 * I.card + 22 + 4 * S.card
  omega

open Classical in
theorem Context.twelve_impossible_of_at_most_six_eight_spoke_highs
    (c : Context G H) (hAlpha : G.indepNum = 12)
    (hFew : (H.filter fun v => spokes G H v = 8).card ≤ 6) : False := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 8 :=
    c.twelve_spokes_eight hAlpha hv
  have hGrade17 (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 17 :=
    c.twelve_grade_add_spokes_le_seventeen_of_eight_bound hAlpha hSpokes hv
  have hGradeTwelve (v : Fin 67) (hv : v ∈ H) (h12 : bareDegree G v = 12) :
      spokes G H v + 2 ≤ (H.filter fun w => spokes G H w = 8).card :=
    c.twelve_grade_twelve_spokes_bound_by_eights hAlpha hSpokes hGrade17 hv h12
  have hSevenGrade (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) :
      bareDegree G v ≤ 9 :=
    c.twelve_seven_spokes_grade_le_nine_of_few_eights hAlpha hSpokes hGrade17 hFew hv hv7
  have hPreGrade (v : Fin 67) (hv : v ∈ H) (hvNot : spokes G H v ≠ 8) :
      bareDegree G v + spokes G H v ≤ 16 := by
    have hTop := bare_degree_le_independence_number G v
    have hc := hSpokes v hv
    by_cases h12 : bareDegree G v = 12
    · have := hGradeTwelve v hv h12
      omega
    by_cases h11 : bareDegree G v = 11
    · have := c.twelve_grade_eleven_spokes_le_five_of_few_eights hAlpha hSpokes hGrade17 hFew hv h11
      omega
    by_cases h7 : spokes G H v = 7
    · have := hSevenGrade v hv h7
      omega
    omega
  have hIsolated (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) : ¬ Bare G v w := by
    intro hvw
    have h := c.twelve_neighbors_are_low_spokes_of_few_eights hAlpha hSpokes hGrade17 hPreGrade
      hFew hv hv8 hvw.1
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hw
  have hGrade8 (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8) : bareDegree G v = 8 := by
    have hEmpty : H.filter (Bare G v) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => hIsolated v hv hv8 w
        (mem_filter.mp hw).1 (mem_filter.mp hw).2
    have hZero : bareContacts G H v = 0 := by simp [bareContacts, hEmpty]
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hGrade16 (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 16 := by
    by_cases hv8 : spokes G H v = 8
    · have := hGrade8 v hv hv8
      omega
    · exact hPreGrade v hv hv8
  obtain ⟨J, hJ⟩ := G.exists_isNIndepSet_indepNum
  have hMany := (c.twelve_selected_eight_spokes_ge_two hAlpha hSpokes hJ.isIndepSet
    (hJ.card_eq.trans hAlpha)).trans (card_le_card (filter_subset_filter _ inter_subset_right))
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 10 :=
    c.twelve_bare_grade_le_ten_after_isolation hAlpha hSpokes hIsolated hMany hGradeTwelve hv
  have hCombined {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I)
      (hu : u ∈ H \ I) (huNot : spokes G H u ≠ 8) :=
    c.non_eight_spoke_isolated_raw_marked_cap hIsolated hGrade16 hI hu huNot
  have hSevenGrade8 (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) :
      bareDegree G v ≤ 8 :=
    c.twelve_seven_spoke_bare_grade_le_eight_of_isolation hAlpha hIsolated hGrade8 hGrade
      hSevenGrade hMany hCombined hv hv7
  have hGrade15 (v : Fin 67) (hv : v ∈ H) (hvNot : spokes G H v ≠ 8) :
      bareDegree G v + spokes G H v ≤ 15 := by
    have hb := hGrade v hv
    have hc := hSpokes v hv
    by_cases hv7 : spokes G H v = 7
    · have := hSevenGrade8 v hv hv7
      omega
    by_cases hv6 : spokes G H v = 6
    · have hb9 : bareDegree G v ≤ 9 := by
        by_contra! hTooLarge
        exact c.twelve_ten_six_impossible_of_caps hAlpha hMany hIsolated
          (fun _ _ hI hu huNot => hCombined hI hu huNot) hv (by omega) hv6
      omega
    omega
  exact c.twelve_impossible_of_few_isolated_eights_and_low_grade_sum hAlpha hSpokes hIsolated
    hGrade8 hGrade hGrade15 hFew hMany

#print axioms Context.twelve_impossible_of_at_most_six_eight_spoke_highs

end Erdos151.Order67.ElevenHighThirteen
