import Order67TenHighTwelveGradeCaps

/-! One retained-terminal argument for the grade bounds at independence eleven. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.eleven_bare_terminal_grade_impossible (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hGrade : 10 ≤ bareDegree G u)
    (hLowSpokes : 6 ≤ spokes G H u)
    (hCase : 7 ≤ spokes G H u ∨ bareDegree G u = 11)
    (hUpper : spokes G H u = 8 ∨
      ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBCard : B.card = bareDegree G u := rfl
  have hCSize : C.card = spokes G H u := rfl
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hBWidth := bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hBWidth
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = bareDegree G u + m := by omega
  have hm : m ≤ 1 := by omega
  have hWidth := enlargement_chain_high_count (H := H) hChain
  obtain ⟨huI, hKeep⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  rw [hCSize] at hKeep
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRanks : I.card = 10 ∨ I.card = 11 := by omega
  rcases hRanks with hI10 | hI11
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
    change 63 ≤ effective G I at hFloor
    have hRaw := c.retained_raw_budget (s := 11) hAll hI hChain (by omega)
      (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
    omega
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
    change 74 ≤ effective G I at hFloor
    have hMark := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
      (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
    have hWidth5 : (I ∩ H).card ≤ 5 := by omega
    have hDeficit : (∑ v ∈ I ∩ H, (8 - spokes G H v)) = 0 := by omega
    rcases hUpper with hEight | hTop
    · omega
    · have hChosen (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 := by
        have hV := hSpoke v (mem_inter.mp hv).2
        have hOne := single_le_sum (s := I ∩ H) (f := fun w => 8 - spokes G H w)
          (fun _ _ => Nat.zero_le _) hv
        exact hTop v (mem_inter.mp hv).2 (by omega)
      have hRaw := c.retained_raw_budget (s := 9) hAll hI hChain (by omega) hChosen
      omega

theorem Context.eleven_eight_spokes_grade_bound (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  exact c.eleven_bare_terminal_grade_impossible hAlpha hSpoke hu (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl hEight)

theorem Context.eleven_seven_spokes_grade_bound (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hSeven : spokes G H u = 7) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  exact c.eleven_bare_terminal_grade_impossible hAlpha hSpoke hu (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (fun _ hv h8 => c.eleven_eight_spokes_grade_bound hAlpha hSpoke hv h8))

theorem Context.eleven_six_spokes_grade_bound (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hSix : spokes G H u = 6) : bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hBound := (bare_degree_le_independence_number G u).trans_eq hAlpha
  exact c.eleven_bare_terminal_grade_impossible hAlpha hSpoke hu (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (fun _ hv h8 => c.eleven_eight_spokes_grade_bound hAlpha hSpoke hv h8))

#print axioms Context.eleven_eight_spokes_grade_bound
#print axioms Context.eleven_seven_spokes_grade_bound
#print axioms Context.eleven_six_spokes_grade_bound

end

end Erdos151.Order67.TenHighThirteen
