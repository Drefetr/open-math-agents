import Order67TenHighThirteenNineRigidity

/-! Bare-grade bound for ten highs at independence thirteen. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At independence twelve no high has twelve bare neighbors. -/
theorem Context.thirteen_bare_grade_le_twelve (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 12 := by
  by_contra! hLarge
  have hGrade : bareDegree G u = 13 := by
    have h := bare_degree_le_independence_number G u
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI13 : I.card = 13 := hGrade
  have huI : u ∉ I := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hWidth : (I ∩ H).card ≤ 9 := by
    have hSub : I ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simp [hu, c.ten] at h
    exact h
  let C := I \ H
  have hCLow : C ⊆ lows H := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x :=
    (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hPart := card_sdiff_add_card_inter I H
  have hCpos : 0 < C.card := by dsimp [C]; omega
  have hBudget := c.retained_subset_spoke_budget hu hCLow sdiff_subset hOld hI
    (EnlargementChain.refl I) (m := 0) (s := 8) (by omega)
    (fun v hv => by
      have hvH := (mem_inter.mp hv).2
      have hBound := hSpokes v hvH
      by_contra! hLarge
      have hNine : spokes G H v = 9 := by omega
      have huv : Bare G u v := (mem_filter.mp (mem_inter.mp hv).1).2
      have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
      exact c.thirteen_nine_spokes_no_high hAlpha hSpokes hvH hu hNine hvu)
  have hHigh := c.high_partition I
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hI13
  change 95 ≤ effective G I at hFloor
  dsimp [C] at hCpos hBudget
  omega


end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_bare_grade_le_twelve
