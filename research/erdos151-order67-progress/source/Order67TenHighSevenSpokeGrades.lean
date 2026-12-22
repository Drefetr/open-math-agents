import Order67TenHighTwelveGradeCaps

/-! Shared ten-high grade refinements at ordinary independence ten or eleven. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.seven_spokes_grade_le_eight_at_most_eleven (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) :
    bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hu9 : bareDegree G u = 9 := by have := hSeven u hu hu7; omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have hC7 : C.card = 7 := hu7
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hBWidth := bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hBWidth
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 9 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  rw [hC7] at hKeep
  have hMark := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    (s := 7) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hRaw := c.retained_raw_budget (s := 10) hAll hI hChain (by omega)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  rw [hB9] at hRaw
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    have hAt (v : Fin 67) (hv : v ∈ I ∩ H) :
        bareDegree G v ≤ 9 + (7 - spokes G H v) := by
      have hvH := (mem_inter.mp hv).2
      by_cases hEq : spokes G H v = 7
      · have := hSeven v hvH hEq
        omega
      · have := hSpoke v hvH
        have := hGrade v hvH
        omega
    have hSelected := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hSelected
    have hLow := c.low_raw_cap (J := I \ H)
      (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
    have hSum := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hSum
    have hRawEq := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRawEq
    obtain ⟨_, hBare⟩ := retained_center_contact hAll hI hChain (by omega)
    have hO := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  · simp [hSize, rankFloor] at hFloor
    omega

open Classical in
private theorem Context.grade_ten_spoke_range_impossible (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10)
    (hRange : spokes G H u = 5 ∨ spokes G H u = 6)
    (hSupplyGrade : ∀ v ∈ H, Bare G u v → spokes G H u ≤ spokes G H v →
      bareDegree G v ≤ spokes G H v + 1 +
        (if spokes G H u = 5 then 2 else 3) * (7 - spokes G H v)) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let S := B ∩ H
  let U := (H \ B).erase u
  let deficit := ∑ v ∈ S, (7 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hu10
  have hCSize : C.card = spokes G H u := rfl
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hWidth := bare_neighborhood_width (G := G) (H := H) u
  change S.card + spokes G H u = bareDegree G u at hWidth
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hMove⟩ := exists_ordinary_enlargement_step hB hNot
    have hI11 : I.card = 11 := by have := hMove.size; omega
    have hMax := hI.card_le_indepNum
    have hChain : EnlargementChain B I 1 := .step hMove.size hMove.lost (.refl I)
    have hKeep := c.retained_subset_spoke_budget hu hCL hCB hOld hI hChain (by omega)
      (s := 7) (fun v hv => hSpoke v (mem_inter.mp hv).2)
    have hFloor := c.local_rank_floor hI
      (ordinary_local_of_maximum_independent hI (by omega)) (by omega) (by omega)
    rw [hI11] at hFloor
    change 74 ≤ effective G I at hFloor
    have hPart := card_sdiff_add_card_inter I H
    have hHigh := c.high_partition I
    omega
  obtain ⟨huB, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hB (.refl B) (by omega)
  rw [hCSize, Nat.sub_zero] at hKeep
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hUCard : U.card + S.card = 9 := by
    have hHigh := c.high_partition B
    have hErase := card_erase_of_mem huOut
    change U.card = (H \ B).card - 1 at hErase
    change (H \ B).card + S.card = 10 at hHigh
    have hNe := card_pos.mpr ⟨u, huOut⟩
    omega
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  change 63 ≤ effective G B at hFloor
  have hMark := c.marked_spoke_shortfall_budget hB huOut (s := 7)
    (fun v hv => hSpoke v (mem_inter.mp hv).2)
  change effective G B + bareContacts G (B \ H) u + deficit + shortage ≤ _ at hMark
  have hPart := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  have hFew : deficit + shortage + spokes G H u ≤ 7 := by omega
  let multiplier := if spokes G H u = 5 then 2 else 3
  have hAt (v : Fin 67) (hv : v ∈ S) :
      bareContacts G U v ≤ multiplier * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hvu := (mem_filter.mp (mem_inter.mp hv).1).2
    have hDef : 7 - spokes G H v ≤ deficit :=
      single_le_sum (s := S) (f := fun w => 7 - spokes G H w)
        (fun _ _ => Nat.zero_le _) hv
    have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
    have hGrade := hSupplyGrade v hvH hvu (by omega)
    have hSub : insert u U ⊆ H := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hu
      · exact (mem_sdiff.mp (mem_of_mem_erase hw)).1
    have hUse := bareContacts_mono_of_subset (G := G) hSub v
    have hRev : Bare G v u :=
      ⟨hvu.1.symm, fun ⟨z, hzv, hzu⟩ => hvu.2 ⟨z, hzu, hzv⟩⟩
    have hCard : bareContacts G (insert u U) v = bareContacts G U v + 1 := by
      have hNot : u ∉ U.filter (Bare G v) := fun h =>
        ne_of_mem_erase (mem_filter.mp h).1 rfl
      simp [bareContacts, filter_insert, hRev, hNot]
    rw [hCard] at hUse
    change bareDegree G v ≤ _ + multiplier * _ at hGrade
    omega
  have hSupply := sum_le_sum hAt
  rw [← mul_sum] at hSupply
  change (∑ v ∈ S, bareContacts G U v) ≤ multiplier * deficit at hSupply
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  rw [sum_bareContacts_comm (G := G) U S] at hDemand
  change (∑ v ∈ S, bareContacts G U v) + shortage = 2 * U.card + _ at hDemand
  rcases hRange with h5 | h6
  · simp [multiplier, h5] at hSupply
    omega
  · simp [multiplier, h6] at hSupply
    omega

open Classical in
theorem Context.grade_ten_spokes_le_four_at_most_eleven (c : Context G H)
    (hAlpha : G.indepNum ≤ 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10) :
    spokes G H u ≤ 4 := by
  have hSix (v : Fin 67) (hv : v ∈ H) (hv6 : spokes G H v = 6) :
      bareDegree G v ≤ 9 := by
    by_contra! hBig
    have hv10 : bareDegree G v = 10 := by have := hGrade v hv; omega
    apply c.grade_ten_spoke_range_impossible hAlpha hSpoke hv hv10 (Or.inr hv6)
    intro w hw _ hwMin
    have hUpper := hSpoke w hw
    have hBound := hGrade w hw
    by_cases hw7 : spokes G H w = 7
    · have := hSeven w hw hw7
      simp [hw7]
      omega
    · simp [hv6]
      omega
  by_contra! hMany
  have hUpper := hSpoke u hu
  have hSixNo : spokes G H u ≠ 6 := fun h => by have := hSix u hu h; omega
  have hSevenNo : spokes G H u ≠ 7 := fun h => by have := hSeven u hu h; omega
  have hu5 : spokes G H u = 5 := by omega
  apply c.grade_ten_spoke_range_impossible hAlpha hSpoke hu hu10 (Or.inl hu5)
  intro v hv _ hvMin
  have hUpper := hSpoke v hv
  have hBound := hGrade v hv
  have hCases : spokes G H v = 5 ∨ spokes G H v = 6 ∨ spokes G H v = 7 := by omega
  rcases hCases with h5 | h6 | h7
  · simp [hu5, h5]
    omega
  · have := hSix v hv h6
    simp [hu5, h6]
    omega
  · have := hSeven v hv h7
    simp [hu5, h7]
    omega

end

#print axioms Context.seven_spokes_grade_le_eight_at_most_eleven
#print axioms Context.grade_ten_spokes_le_four_at_most_eleven

end Erdos151.Order67.TenHighThirteen
