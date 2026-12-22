import Order67TenHighThirteenSpokes

/-! Nine-spoke rigidity in the ten-high rank-thirteen case. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A nine-spoke center cannot start a row with one bare high neighbor. -/
theorem Context.thirteen_nine_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCLow h)).2 hy
  have hC : C.card = 9 := hNine
  have hB : B.card = 10 := by simp [B, hyC, hC]
  have hBH : (B ∩ H).card = 1 := by
    have hCH : C ∩ H = ∅ := low_inter_empty hCLow
    simp [B, insert_inter, hy, hCH]
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huy⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 3 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_subset_spoke_budget hu hCLow (subset_insert y C) hOld hI hChain
    (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega



open Classical in
theorem Context.thirteen_nine_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u = 9 := by
  have hEmpty : (H.filter (Bare G u)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.thirteen_nine_spokes_no_high hAlpha hSpokes hu hyH hNine huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega



end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_nine_spokes_grade
