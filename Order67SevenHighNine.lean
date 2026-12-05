import Order67AtMostFourHighVerifiedFloors
import Order67SevenHighCutPhysical
import Order67SevenHighNineGrades
import Order67SevenLowSpokes

/-! Exclude exactly seven highs at ordinary independence nine. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem seven_high_pair_avoidable_of_three_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u v : Fin 67} (hG : G.CliqueFree 4) (hH : H.card = 7)
    (hDegree : ∀ x, G.degree x ≤ 13) (huH : u ∈ H) (hvH : v ∈ H) (huv : u ≠ v)
    (hNoBare : ¬ Bare G u v) (huGrade : 6 ≤ bareDegree G u)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : 3 ≤ bareContacts G (univ \ H) u)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I := by
  let B := univ.filter (Bare G u)
  let N := (univ \ H).filter (Bare G u)
  obtain ⟨L, hLN, hL3⟩ := exists_subset_card_eq (show 3 ≤ N.card from hSpokes)
  have hLB : L ⊆ B := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp (hLN hx)).2⟩
  have hB : 6 ≤ B.card := huGrade
  have hBdiff : 3 ≤ (B \ L).card := by rw [card_sdiff_of_subset hLB, hL3]; omega
  obtain ⟨R, hR, hR3⟩ := exists_subset_card_eq hBdiff
  let C := L ∪ R
  have hDis : Disjoint L R := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hR hy)).2 hx
  have hC6 : C.card = 6 := by rw [show C = L ∪ R by rfl, card_union_of_disjoint hDis, hL3, hR3]
  have hNeighbors (x : Fin 67) (hx : x ∈ C) : Bare G u x := by
    rcases mem_union.mp hx with hxL | hxR
    · exact (mem_filter.mp (hLB hxL)).2
    · exact (mem_filter.mp (mem_sdiff.mp (hR hxR)).1).2
  have hSub : C ∩ H ⊆ R := by
    intro x hx
    obtain ⟨hxC, hxH⟩ := mem_inter.mp hx
    rcases mem_union.mp hxC with hxL | hxR
    · exact ((mem_sdiff.mp (mem_filter.mp (hLN hxL)).1).2 hxH).elim
    · exact hxR
  have hWidth := (card_le_card hSub).trans_eq hR3
  exact seven_high_pair_avoidable_from_six_bare_neighbors hG hDegree hH huH hvH huv hNoBare
    hC6 hNeighbors hLow (Or.inl ⟨hGrade, hWidth⟩) hFloor

open Classical in
theorem seven_highs_independence_nine_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 7) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) : False := by
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6 :=
    six_low_spokes_at_independence_nine_of_at_most_ten_highs hG hNo14 (by omega) hAlpha hLow
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 :=
    effective_floor_at_local_nine hG hNo14 hI (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hGrade (u : Fin 67) (_ : u ∈ H) : bareDegree G u ≤ 7 :=
    seven_highs_bare_degree_le_seven_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor u
  have hAvoid (u : Fin 67) (hu : u ∈ H) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I := by
    obtain ⟨C, hSub, hC6⟩ := exists_subset_card_eq (hHigh u hu)
    have hC : G.IsIndepSet C := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
    exact six_independent_neighbors_force_avoiding_nine hG hDegree hC hC6
      (fun x hx => (mem_filter.mp (hSub hx)).2.1)
  refine seven_high_cut_of_physical_avoidance hH hLow (fun x hx => ⟨hHigh x hx, hGrade x hx⟩)
    hSpokes hFloor hAvoid ?_
  intro u hu v hv huv hNonbare hAtLeastOne
  rcases hAtLeastOne with huSpokes | hvSpokes
  · exact seven_high_pair_avoidable_of_three_low_spokes hG hH hDegree hu hv huv hNonbare
      (hHigh u hu) hGrade hLow huSpokes hFloor
  · have hReverse : ¬ Bare G v u := fun h =>
      hNonbare ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
    obtain ⟨I, hI, hI9, hvI, huI⟩ := seven_high_pair_avoidable_of_three_low_spokes hG hH hDegree
      hv hu huv.symm hReverse (hHigh v hv) hGrade hLow hvSpokes hFloor
    exact ⟨I, hI, hI9, huI, hvI⟩

#print axioms seven_highs_independence_nine_impossible

end Erdos151.Order67
