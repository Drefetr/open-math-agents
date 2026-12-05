import Order67ElevenHighThirteenInitial

/-! Grade bounds once nine-spoke highs have no bare high neighbors. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem bare_grade_spoke_split (u : Fin 67) :
    bareDegree G u = spokes G H u + bareContacts G H u := by
  simpa [bareDegree, bareContacts, spokes, lows] using
    (bareContacts_partition (I := univ) (H := H) (G := G) u).symm

open Classical in
theorem nine_spoke_no_bare_high
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hc : spokes G H v = 9) :
    ¬ Bare G v u := by
  intro hvu
  have hDegree := hNine v hv hc
  have hSplit := bare_grade_spoke_split (G := G) (H := H) v
  have hPos : 0 < bareContacts G H v := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hvu⟩⟩
  omega

open Classical in
/-- A chain from the full bare neighborhood retains low contacts at its center. -/
theorem bare_chain_retained_spoke_count {I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hI : G.IsIndepSet I) (hChain : EnlargementChain (univ.filter (Bare G u)) I m)
    (hSmall : m < bareDegree G u) :
    u ∉ I ∧ spokes G H u - m ≤ bareContacts G (I \ H) u := by
  obtain ⟨huI, hRetain⟩ := retained_center_contact
    (fun _ hv => (mem_filter.mp hv).2) hI hChain hSmall
  have hBound : bareContacts G (I ∩ H) u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hDegree := bare_grade_spoke_split (G := G) (H := H) u
  change bareDegree G u - m ≤ bareContacts G I u at hRetain
  exact ⟨huI, by omega⟩

open Classical in
/-- From a bare neighborhood, every chosen nine-spoke high is a new vertex. -/
theorem bare_chain_spoke_sum_le {I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    (hu : u ∈ H) (hChain : EnlargementChain (univ.filter (Bare G u)) I m) :
    (∑ v ∈ I ∩ H, spokes G H v) ≤ 8 * (I ∩ H).card + 2 * m := by
  let S := I ∩ H
  have hNew : S.filter (fun v => spokes G H v = 9) ⊆ I \ univ.filter (Bare G u) := by
    intro v hv
    obtain ⟨hvS, hvNine⟩ := mem_filter.mp hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hvS
    refine mem_sdiff.mpr ⟨hvI, ?_⟩
    intro hvOld
    have huv := (mem_filter.mp hvOld).2
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    exact nine_spoke_no_bare_high hNine hvH hu hvNine hvu
  have hCount := (card_le_card hNew).trans (enlargement_chain_bounds hChain).2.2
  have hEach (v : Fin 67) (hv : v ∈ S) :
      spokes G H v ≤ 8 + if spokes G H v = 9 then 1 else 0 := by
    have hCap := hSpokes v (mem_inter.mp hv).2
    split <;> omega
  have hSum := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← sum_filter] at hSum
  simp [Nat.mul_comm] at hSum
  exact hSum.trans (Nat.add_le_add_left hCount _)

open Classical in
/-- The marked cap for a chain whose old neighbors have at most eight spokes. -/
theorem Context.bare_chain_eight_spoke_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {I : Finset (Fin 67)} {u : Fin 67} {m : Nat} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain (univ.filter (Bare G u)) I m)
    (hSmall : m < bareDegree G u) :
    effective G I + (spokes G H u - m) ≤
      5 * (I \ H).card + 8 * (I ∩ H).card + 2 * m + 2 * (H \ I).card := by
  obtain ⟨huI, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hSmall
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hSum := bare_chain_spoke_sum_le hSpokes hNine hu hChain
  omega

open Classical in
theorem Context.thirteen_bare_grade_le_twelve_of_nine_rigid (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 12 := by
  by_contra! hLarge
  have hDegree := bare_degree_le_independence_number G u
  have hGrade : bareDegree G u = 13 := by omega
  let B := univ.filter (Bare G u)
  have hB : B.card = 13 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut : B ∩ H ⊆ H.erase u := by
    intro v hv
    obtain ⟨hvB, hvH⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun h => huB (h ▸ hvB), hvH⟩
  have hWidth : (B ∩ H).card ≤ 10 := by
    simpa [hu, c.eleven] using card_le_card hCut
  have hDiff : (B \ H).card = spokes G H u := by
    have hEq : B \ H = (lows H).filter (Bare G u) := by
      ext v
      simp [B, lows, and_comm]
    exact congrArg card hEq
  have hBudget := c.bare_chain_eight_spoke_budget hSpokes hNine hu hInd
    (EnlargementChain.refl B) (by omega)
  have hLow := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  have hFloor : 95 ≤ effective G B := effective_floor_at_independent_thirteen c.no14 hInd hB
  omega

open Classical in
/-- Bare grade twelve has at most five low spokes under nine-spoke rigidity. -/
theorem Context.thirteen_grade_twelve_spokes_le_five (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 12) : spokes G H u ≤ 5 := by
  by_contra! hMany
  let B := univ.filter (Bare G u)
  have hB : B.card = 12 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hBC : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext v
      simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBC] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hBudget := c.bare_chain_eight_spoke_budget hSpokes hNine hu hI hChain (by omega)
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

theorem Context.thirteen_bare_grade_le_eleven_of_six_spokes (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hLower : 6 ≤ spokes G H u) : bareDegree G u ≤ 11 := by
  have hMax := c.thirteen_bare_grade_le_twelve_of_nine_rigid hAlpha hSpokes hNine hu
  by_contra! hLarge
  have hTwelve := c.thirteen_grade_twelve_spokes_le_five hAlpha hSpokes hNine hu (by omega)
  omega

open Classical in
theorem Context.thirteen_eight_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) : bareDegree G u ≤ 10 := by
  have hMax := c.thirteen_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu (by omega)
  by_contra! hLarge
  let B := univ.filter (Bare G u)
  have hGrade : bareDegree G u = 11 := by omega
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hBC : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext v
      simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBC] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hBudget := c.bare_chain_eight_spoke_budget hSpokes hNine hu hI hChain (by omega)
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

/-- The additive grade cap follows before the sharper seven-spoke bound. -/
theorem Context.thirteen_grade_add_spokes_le_eighteen (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 18 := by
  have h9 := hSpokes u hu
  have h12 := c.thirteen_bare_grade_le_twelve_of_nine_rigid hAlpha hSpokes hNine hu
  by_cases hSix : 6 ≤ spokes G H u
  · have h11 := c.thirteen_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu hSix
    by_cases hEight : spokes G H u = 8
    · have h10 := c.thirteen_eight_spokes_grade_le_ten hAlpha hSpokes hNine hu hEight
      omega
    · by_cases hIsNine : spokes G H u = 9
      · have h := hNine u hu hIsNine
        omega
      · omega
  · omega

open Classical in
/-- Combine retained raw excess and the selected grade-plus-spoke bound. -/
theorem Context.bare_chain_raw_add_spoke_budget (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} {m s : Nat} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain (univ.filter (Bare G u)) I m)
    (hSmall : m < bareDegree G u)
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v + spokes G H v ≤ s) :
    2 * effective G I + (spokes G H u - m) + (bareDegree G u - m - 2) ≤
      10 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  obtain ⟨huI, hSpokeRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hSmall
  obtain ⟨_, hRawRetain⟩ := retained_center_contact
    (fun _ hv => (mem_filter.mp hv).2) hI hChain hSmall
  change bareDegree G u - m ≤ bareContacts G I u at hRawRetain
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hExcess := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (s := univ \ I) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hLow := c.low_raw_cap (J := I \ H) (by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  have hSel := sum_le_sum (s := I ∩ H) hGrade
  rw [sum_add_distrib] at hSel
  simp [Nat.mul_comm] at hSel
  have hAll : (I \ H) ∪ (I ∩ H) = I := by
    ext v
    simp
    tauto
  have hDisj : Disjoint (I \ H) (I ∩ H) := disjoint_left.mpr fun _ hv hw =>
    (mem_sdiff.mp hv).2 (mem_inter.mp hw).2
  have hRawSplit : (∑ v ∈ I, bareDegree G v) =
      (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ I ∩ H, bareDegree G v) := by
    simpa only [hAll] using (sum_union (f := bareDegree G) hDisj)
  rw [hRawSplit] at hRaw
  omega

open Classical in
theorem Context.thirteen_seven_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hSeven : spokes G H u = 7) : bareDegree G u ≤ 10 := by
  have hMax := c.thirteen_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu (by omega)
  by_contra! hLarge
  let B := univ.filter (Bare G u)
  have hGrade : bareDegree G u = 11 := by omega
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  have hBC : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext v
      simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBC] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hBudget := c.bare_chain_eight_spoke_budget hSpokes hNine hu hI hChain (by omega)
  have hRaw := c.bare_chain_raw_add_spoke_budget hu hI hChain (s := 18) (by omega)
    (fun v hv => c.thirteen_grade_add_spokes_le_eighteen hAlpha hSpokes hNine (mem_inter.mp hv).2)
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_bare_grade_le_twelve_of_nine_rigid
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_eight_spokes_grade_le_ten
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_seven_spokes_grade_le_ten
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_grade_add_spokes_le_eighteen
