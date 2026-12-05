import Order67EightHighNine
import Order67NineHighCutPhysical
import Order67NineHighNineGrades

/-! Supply the nine-high profile at ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
open Classical in
theorem nine_highs_profile_at_independence_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 9) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hAtlas : ∀ B : SimpleGraph (Fin 9), AtlasTriangleFree B →
      ∃ i : Fin 1897, Nonempty (B ≃g atlasGraphAtNine i))
    (hTripleFromNeighbors : ∀ (A C : Finset (Fin 67)) (u : Fin 67),
      A ⊆ H → A.card = 3 → u ∈ A → C.card = 6 → C ⊆ univ \ H →
      (∀ x ∈ C, Bare G u x) → ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ Disjoint I A) :
    ∃ (i : Fin 1897) (c : Fin 9 → Nat),
      NineHighProjectedProfile (atlasGraphOfRows (atlasLevel9Rows[i.val]?.getD #[])) c := by
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hSpokes := six_low_spokes_at_independence_nine_of_at_most_ten_highs hG hNo14
    (by omega : H.card ≤ 10) hAlpha hLow
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 :=
    effective_floor_at_local_nine hG hNo14 hI (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hUpper := nine_highs_bare_degree_le_seven_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  have hGrade (x : Fin 67) (hx : x ∈ H) : 6 ≤ bareDegree G x ∧ bareDegree G x ≤ 7 :=
    ⟨hHigh x hx, hUpper x⟩
  have hOne (u : Fin 67) (hu : u ∈ H) : ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I := by
    obtain ⟨C, hSub, hC6⟩ := exists_subset_card_eq (hHigh u hu)
    have hC : G.IsIndepSet C := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
    exact six_independent_neighbors_force_avoiding_nine hG hDegree hC hC6
      (fun x hx => (mem_filter.mp (hSub hx)).2.1)
  refine nine_high_profile_of_physical_avoidance hH hAtlas hLow hGrade hSpokes hFloor hOne ?_ ?_
    (fun _ _ => independent_nine_retaining_bare_seven hG hDegree)
  · intro u hu v hv huv hRequired
    have hPick (x y : Fin 67) (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
        (hUsable : (¬ Bare G x y ∧ 3 ≤ bareContacts G (univ \ H) x) ∨
          bareContacts G (univ \ H) x = 6) :
        ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ x ∉ I ∧ y ∉ I :=
      high_pair_avoidance_of_spokes hG hH.le hDegree hx hy hxy hGrade hLow hUsable hFloor
    rcases hRequired with hu6 | hv6 | ⟨hNoBare, hu3 | hv3⟩
    · exact hPick u v hu hv huv (Or.inr hu6)
    · obtain ⟨I, hI, hI9, hvI, huI⟩ := hPick v u hv hu huv.symm (Or.inr hv6)
      exact ⟨I, hI, hI9, huI, hvI⟩
    · exact hPick u v hu hv huv (Or.inl ⟨hNoBare, hu3⟩)
    · have hReverse : ¬ Bare G v u := fun h =>
        hNoBare ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
      obtain ⟨I, hI, hI9, hvI, huI⟩ := hPick v u hv hu huv.symm (Or.inl ⟨hReverse, hv3⟩)
      exact ⟨I, hI, hI9, huI, hvI⟩
  · intro A hAH hA3 hRequired
    obtain ⟨u, hu, hSix⟩ := hRequired
    let C := (univ \ H).filter (Bare G u)
    exact hTripleFromNeighbors A C u hAH hA3 hu hSix (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2)

#print axioms nine_highs_profile_at_independence_nine

end Erdos151.Order67
