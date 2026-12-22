import Order67ElevenHighThirteenAfterNine

/-! The eight-spoke bound for eleven highs at independence twelve. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem full_bare_neighborhood_high_count (u : Fin 67) :
    ((univ.filter (Bare G u)) ∩ H).card = bareContacts G H u := by
  have hEq : (univ.filter (Bare G u)) ∩ H = H.filter (Bare G u) := by
    ext v
    simp [and_comm]
  exact congrArg card hEq

open Classical in
/-- At least six low spokes exclude bare grade twelve. -/
theorem Context.twelve_grade_twelve_spokes_le_five_of_nine_rigid (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hGrade : bareDegree G u = 12) : spokes G H u ≤ 5 := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 12 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  by_contra! hSix
  have hLocal := ordinary_local_of_maximum_independent hInd (hB.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G B := effective_floor_at_local_twelve c.fourFree c.no14 hInd hLocal hB
  have hBudget := c.bare_chain_eight_spoke_budget hSpokes hNine hu hInd
    (EnlargementChain.refl B) (by omega)
  have hWidth : (B ∩ H).card = bareContacts G H u := full_bare_neighborhood_high_count u
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hLow := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  omega

theorem Context.twelve_bare_grade_le_eleven_of_six_spokes (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hSix : 6 ≤ spokes G H u) : bareDegree G u ≤ 11 := by
  have hCap := bare_degree_le_independence_number G u
  by_contra! hLarge
  have h := c.twelve_grade_twelve_spokes_le_five_of_nine_rigid hAlpha hSpokes hNine hu (by omega)
  omega

open Classical in
theorem Context.twelve_eight_spokes_grade_le_ten_of_nine_rigid (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u ≤ 10 := by
  have hCap := c.twelve_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu (by omega)
  by_contra! hLarge
  let B := univ.filter (Bare G u)
  have hGrade : bareDegree G u = 11 := by omega
  have hB : B.card = 11 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [full_bare_neighborhood_high_count] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCap := c.bare_chain_eight_spoke_budget hSpokes hNine hu hI hChain (by omega)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

theorem Context.twelve_grade_add_spokes_le_eighteen (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 18 := by
  have hMax := bare_degree_le_independence_number G u
  have hUpper := hSpokes u hu
  by_cases hSix : 6 ≤ spokes G H u
  · have h11 := c.twelve_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu hSix
    by_cases hu8 : spokes G H u = 8
    · have h10 := c.twelve_eight_spokes_grade_le_ten_of_nine_rigid hAlpha hSpokes hNine hu hu8
      omega
    · by_cases hu9 : spokes G H u = 9
      · have h9 := hNine u hu hu9
        omega
      · omega
  · omega

open Classical in
private theorem Context.twelve_exclude_seven_spoke_eleven_or_eight_spoke_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H)
    (hType : (bareDegree G u = 11 ∧ spokes G H u = 7) ∨
      (bareDegree G u = 10 ∧ spokes G H u = 8)) : False := by
  let B := univ.filter (Bare G u)
  have hB : B.card = bareDegree G u := rfl
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [full_bare_neighborhood_high_count] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hBudget := c.bare_chain_raw_add_spoke_budget hu hI hChain (s := 18) (by omega)
    (fun v hv => c.twelve_grade_add_spokes_le_eighteen hAlpha hSpokes hNine (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

theorem Context.twelve_seven_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 10 := by
  have hCap := c.twelve_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu (by omega)
  by_contra! hLarge
  exact c.twelve_exclude_seven_spoke_eleven_or_eight_spoke_ten hAlpha hSpokes hNine hu
    (Or.inl ⟨by omega, hu7⟩)

theorem Context.twelve_eight_spokes_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u ≤ 9 := by
  have hCap := c.twelve_eight_spokes_grade_le_ten_of_nine_rigid hAlpha hSpokes hNine hu hu8
  by_contra! hLarge
  exact c.twelve_exclude_seven_spoke_eleven_or_eight_spoke_ten hAlpha hSpokes hNine hu
    (Or.inr ⟨by omega, hu8⟩)

theorem Context.twelve_grade_add_spokes_eq_eighteen_only_nine (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) (hEq : bareDegree G u + spokes G H u = 18) : spokes G H u = 9 := by
  have hMax := bare_degree_le_independence_number G u
  have hUpper := hSpokes u hu
  have hSix : 6 ≤ spokes G H u := by omega
  have h11 := c.twelve_bare_grade_le_eleven_of_six_spokes hAlpha hSpokes hNine hu hSix
  have h7 : 7 ≤ spokes G H u := by omega
  by_cases hu7 : spokes G H u = 7
  · have h10 := c.twelve_seven_spokes_grade_le_ten hAlpha hSpokes hNine hu hu7
    omega
  · by_cases hu8 : spokes G H u = 8
    · have h9 := c.twelve_eight_spokes_grade_le_nine hAlpha hSpokes hNine hu hu8
      omega
    · omega

open Classical in
/-- The remaining nine-spoke center forces an impossible rank-twelve equality. -/
theorem Context.twelve_spokes_eight_of_nine_rigid (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hNine : ∀ v ∈ H, spokes G H v = 9 → bareDegree G v = 9)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 8 := by
  by_contra! hLarge
  have hu9 : spokes G H u = 9 := by have := hSpokes u hu; omega
  have hGrade := hNine u hu hu9
  let B := univ.filter (Bare G u)
  have hB : B.card = 9 := hGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  let S := I ∩ H
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [full_bare_neighborhood_high_count] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + S.card = I.card at hLow
  change (H \ I).card + S.card = 11 at hHigh
  change S.card + _ ≤ bareContacts G H u + 2 * m at hWidth
  have hGradeCap (v : Fin 67) (hv : v ∈ S) : bareDegree G v + spokes G H v ≤ 18 :=
    c.twelve_grade_add_spokes_le_eighteen hAlpha hSpokes hNine (mem_inter.mp hv).2
  have hBudget := c.bare_chain_raw_add_spoke_budget hu hI hChain (s := 18) (by omega) hGradeCap
  change 2 * effective G I + (spokes G H u - m) + (bareDegree G u - m - 2) ≤
    10 * (I \ H).card + 18 * S.card + 2 * (H \ I).card at hBudget
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h | h | h | h12
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h] at hFloor
    omega
  · simp [rankFloor, h12] at hFloor
    have hWidthSix : S.card = 6 := by omega
    obtain ⟨huI, hRetainLow⟩ := bare_chain_retained_spoke_count (H := H) hI hChain (by omega)
    have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
    obtain ⟨_, hRetainFull⟩ := retained_center_contact hOld hI hChain (by omega)
    have hMarked := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    have hSpokeSum : 50 ≤ ∑ v ∈ S, spokes G H v := by
      change effective G I + bareContacts G (I \ H) u + _ ≤
        5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
      omega
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hRawCut := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hRawCut
    rw [sdiff_inter_self_left] at hRawCut
    have hLowCap := c.low_raw_cap (J := I \ H)
      (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    have hGradeSum : 58 ≤ ∑ v ∈ S, bareDegree G v := by omega
    have hSum : 108 ≤ ∑ v ∈ S, (bareDegree G v + spokes G H v) := by
      rw [sum_add_distrib]
      omega
    have hAllNine (v : Fin 67) (hv : v ∈ S) : spokes G H v = 9 := by
      have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 18)
        (fun w hw => hGradeCap w (mem_of_mem_erase hw))
      rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hWidthSix] at hRest
      have hRemove := sum_erase_add S (fun w => bareDegree G w + spokes G H w) hv
      have hExact : bareDegree G v + spokes G H v = 18 := by have := hGradeCap v hv; omega
      exact c.twelve_grade_add_spokes_eq_eighteen_only_nine hAlpha hSpokes hNine (mem_inter.mp hv).2 hExact
    have hB9 : (∑ v ∈ S, bareDegree G v) = 54 := by
      calc
        _ = ∑ _v ∈ S, (9 : Nat) := sum_congr rfl fun v hv => hNine v (mem_inter.mp hv).2 (hAllNine v hv)
        _ = _ := by simp [hWidthSix]
    omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_eight_spokes_grade_le_nine
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_spokes_eight_of_nine_rigid
