import Order67TenHighTwelveGradeCaps

/-! Eight-spoke rigidity at ordinary independence eleven, from grade caps. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The raw and marked contributions at an omitted center share this bound. -/
theorem Context.eleven_effective_grade_spoke_sum (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∉ I) :
    effective G I + (bareContacts G (I \ H) u - 2) + (∑ v ∈ I ∩ H, spokes G H v) ≤
      5 * (I \ H).card + (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  have hDiff : I \ (I ∩ H) = I \ H := by ext v; simp
  rw [hDiff] at hCut
  have hLow := c.low_raw_cap (J := I \ H) (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  rw [sum_add_distrib]
  omega

open Classical in
/-- An eight-spoke high is bare-isolated among highs under the preliminary
six-, seven-, and eight-spoke grade caps. -/
theorem Context.eleven_eight_spokes_grade_of_bounds (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hEightGrade : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9)
    (hSevenGrade : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hSixGrade : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 10)
    {u : Fin 67} (hu : u ∈ H) (hEight : spokes G H u = 8) :
    bareDegree G u = 8 := by
  have hGradeSum (v : Fin 67) (hv : v ∈ H) :
      bareDegree G v + spokes G H v ≤ 16 + if spokes G H v = 8 then 1 else 0 := by
    have hc := hSpokes v hv
    have hb := (bare_degree_le_independence_number G v).trans_eq hAlpha
    by_cases h8 : spokes G H v = 8
    · have := hEightGrade v hv h8
      simp [h8]
      omega
    · by_cases h7 : spokes G H v = 7
      · have := hSevenGrade v hv h7
        simp [h8]
        omega
      · by_cases h6 : spokes G H v = 6
        · have := hSixGrade v hv h6
          simp [h8]
          omega
        · simp [h8]
          omega
  rw [← hEight]
  apply bare_grade_eq_spokes_of_no_high
  intro v hv huv
  let C := (lows H).filter (Bare G u)
  let B := insert v C
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC8 : C.card = 8 := hEight
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  have hB9 : B.card = 9 := by simp [B, hvC, hC8]
  have hBH : (B ∩ H).card = 1 := by simp [B, hv, low_inter_empty hCL]
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huv⟩
    · exact mem_filter.mpr ⟨mem_univ _, hOld x hx⟩
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp (hSub hx)).2
  have hB : G.IsIndepSet B := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 9 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL (subset_insert v C) hOld hI hChain (by omega)
  rw [hC8] at hContact
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hRaw := c.eleven_effective_grade_spoke_sum hI huI
  have hRawSimple := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 11) (fun w _ => (bare_degree_le_independence_number G w).trans_eq hAlpha)
  let K := (I ∩ H).filter fun w => spokes G H w = 8
  have hK : K.card ≤ (I ∩ H).card := card_le_card (filter_subset _ _)
  have hSum : (∑ w ∈ I ∩ H, (bareDegree G w + spokes G H w)) ≤
      16 * (I ∩ H).card + K.card := by
    calc
      _ ≤ ∑ w ∈ I ∩ H, (16 + if spokes G H w = 8 then 1 else 0) :=
        sum_le_sum (fun w hw => hGradeSum w (mem_inter.mp hw).2)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [K, Nat.mul_comm]
  have hUpper : (∑ w ∈ I ∩ H, spokes G H w) ≤ 8 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H)
      (fun w hw => hSpokes w (mem_inter.mp hw).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    have hEq : (∑ w ∈ I ∩ H, spokes G H w) =
        ∑ _w ∈ I ∩ H, (8 : Nat) := by
      simp only [sum_const, smul_eq_mul]
      omega
    have hEach := (sum_eq_sum_iff_of_le
      (fun w hw => hSpokes w (mem_inter.mp hw).2)).mp hEq
    have hTight := c.retained_raw_budget hBare hI hChain (by omega) (s := 9)
      (fun w hw => hEightGrade w (mem_inter.mp hw).2 (hEach w hw))
    omega

open Classical in
/-- Eight-spoke rigidity forces bare grade at most ten. -/
theorem Context.eleven_bare_grade_le_ten_of_bounds (c : Context G H)
    (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hEightGrade : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 9)
    (hSevenGrade : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 9)
    (hSixGrade : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 10)
    (u : Fin 67) : bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hU : bareDegree G u = 11 := by
    have h := bare_degree_le_independence_number G u
    omega
  have hu : u ∈ H := by
    by_contra h
    have := c.lowGrade u h
    omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 11 := hU
  have hBInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card ≤ 9 := by
    have hSub : B ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huB (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simpa [hu, c.ten] using h
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hPart := card_sdiff_add_card_inter B H
  have hDiff : B \ H = C := by
    ext x
    simp [B, C, lows]
    tauto
  rw [hDiff, hB] at hPart
  have hC2 : 2 ≤ C.card := by omega
  have hSelected (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ 7 := by
    have hvH := (mem_inter.mp hv).2
    have huv : Bare G u v := (mem_filter.mp (mem_inter.mp hv).1).2
    exact bare_neighbor_spokes_le_of_isolated_top hu huv (hSpokes v hvH)
      (fun hEight => c.eleven_eight_spokes_grade_of_bounds hAlpha hSpokes
        hEightGrade hSevenGrade hSixGrade hvH hEight)
  have hBudget := c.retained_subset_spoke_budget hu hCL hCB hOld hBInd
    (EnlargementChain.refl B) (m := 0) (s := 7) (by omega) hSelected
  rw [hDiff] at hBudget
  have hLocal := ordinary_local_of_maximum_independent hBInd (by omega)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hBInd hLocal hB
  change 74 ≤ effective G B at hFloor
  have hHigh := c.high_partition B
  omega

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.eleven_eight_spokes_grade_of_bounds
#print axioms Erdos151.Order67.TenHighThirteen.Context.eleven_bare_grade_le_ten_of_bounds
