import Order67AtMostFourHighVerifiedFloors
import Order67EightHighCutPhysical
import Order67EightHighNineGrades
import Order67OrdinaryTerminalBudget
import Order67SevenHighPairAvoidance
import Order67SevenLowSpokes

/-! Exclude exactly eight highs at ordinary independence nine. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A bare seven enlarges twice, retaining at least five original neighbors. -/
theorem independent_nine_retaining_bare_seven {G : SimpleGraph (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ x, G.degree x ≤ 13) (hu : bareDegree G u = 7) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
      ((univ.filter (Bare G u)) \ I).card ≤ 2 ∧ (I \ univ.filter (Bare G u)).card ≤ 4 := by
  let B := univ.filter (Bare G u)
  have hB7 : B.card = 7 := hu
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hBudget := ordinary_local_deficit_private_excess_bound hG hB hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNonlocal
  have hJ8 : J.card = 8 := by have := hStep.size; omega
  have hJRetain : 6 ≤ (B ∩ J).card := by
    have := card_sdiff_add_card_inter B J
    have := hStep.lost
    omega
  have hJNonlocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B ∩ J).card by omega)
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have huJ : u ∉ J := fun huJ => hJ huJ (mem_inter.mp hx).2 hux.1.ne hux.1
    have hNeighbors : (B ∩ J).card ≤ bareContacts G J u := card_le_card (by
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩)
    have hCharge := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hJ hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    omega
  obtain ⟨I, hI, hSecond⟩ := exists_ordinary_enlargement_step hJ hJNonlocal
  have hChain : EnlargementChain B I 2 :=
    .step hStep.size hStep.lost (.step hSecond.size hSecond.lost (.refl I))
  obtain ⟨hSize, hOld, hNew⟩ := enlargement_chain_bounds hChain
  have huI : u ∉ I := by
    intro huI
    have hPart := card_sdiff_add_card_inter B I
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B ∩ I).card by omega)
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    exact hI huI (mem_inter.mp hx).2 hux.1.ne hux.1
  exact ⟨I, hI, by omega, huI, hOld, hNew⟩

open Classical in
theorem high_pair_avoidance_of_spokes {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {u v : Fin 67} (hG : G.CliqueFree 4) (hH : H.card ≤ 9)
    (hDegree : ∀ x, G.degree x ≤ 13) (huH : u ∈ H) (hvH : v ∈ H) (huv : u ≠ v)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x ∧ bareDegree G x ≤ 7)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hUsable : (¬ Bare G u v ∧ 3 ≤ bareContacts G (univ \ H) u) ∨
      bareContacts G (univ \ H) u = 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I := by
  let B := univ.filter (Bare G u)
  let N := (univ \ H).filter (Bare G u)
  have hWitness : ∃ C : Finset (Fin 67), C.card = 6 ∧ C ⊆ B ∧ v ∉ C ∧ (C ∩ H).card ≤ 3 := by
    rcases hUsable with ⟨hNonbare, hSpokes⟩ | hSix
    · obtain ⟨L, hLN, hL3⟩ := exists_subset_card_eq (show 3 ≤ N.card from hSpokes)
      have hLB : L ⊆ B := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp (hLN hx)).2⟩
      have hB : 6 ≤ B.card := (hHigh u huH).1
      have hBdiff : 3 ≤ (B \ L).card := by rw [card_sdiff_of_subset hLB, hL3]; omega
      obtain ⟨R, hR, hR3⟩ := exists_subset_card_eq hBdiff
      have hDis : Disjoint L R := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hR hy)).2 hx
      have hC6 : (L ∪ R).card = 6 := by rw [card_union_of_disjoint hDis, hL3, hR3]
      have hSubB : L ∪ R ⊆ B := union_subset hLB (hR.trans sdiff_subset)
      refine ⟨L ∪ R, hC6, hSubB, fun h => hNonbare (mem_filter.mp (hSubB h)).2, ?_⟩
      have hSub : (L ∪ R) ∩ H ⊆ R := by
        intro x hx
        obtain ⟨hxC, hxH⟩ := mem_inter.mp hx
        rcases mem_union.mp hxC with hxL | hxR
        · exact ((mem_sdiff.mp (mem_filter.mp (hLN hxL)).1).2 hxH).elim
        · exact hxR
      exact (card_le_card hSub).trans_eq hR3
    · have hN6 : N.card = 6 := hSix
      have hNB : N ⊆ B := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      have hNLow : N ⊆ univ \ H := filter_subset _ _
      refine ⟨N, hN6, hNB, fun h => (mem_sdiff.mp (hNLow h)).2 hvH, ?_⟩
      rw [AtMostFiveHigh.low_inter_empty hNLow, card_empty]
      decide
  obtain ⟨C, hC6, hCB, hvC, hWidth⟩ := hWitness
  exact nine_or_fewer_high_pair_avoidable_from_six_bare_neighbors hG hDegree hH huH hvH huv hvC hC6
    (fun x hx => (mem_filter.mp (hCB hx)).2) hLow (Or.inl ⟨fun x hx => (hHigh x hx).2, hWidth⟩) hFloor

open Classical in
theorem eight_highs_independence_nine_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 8) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ x ∈ H, 6 ≤ bareDegree G x) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) : False := by
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hSpokes := six_low_spokes_at_independence_nine_of_at_most_ten_highs hG hNo14 (by omega : H.card ≤ 10) hAlpha hLow
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 :=
    effective_floor_at_local_nine hG hNo14 hI (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hUpper := eight_highs_bare_degree_le_seven_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  have hGrade (x : Fin 67) (hx : x ∈ H) : 6 ≤ bareDegree G x ∧ bareDegree G x ≤ 7 := ⟨hHigh x hx, hUpper x⟩
  have hAvoid (u : Fin 67) (hu : u ∈ H) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I := by
    obtain ⟨C, hSub, hC6⟩ := exists_subset_card_eq (hHigh u hu)
    have hC : G.IsIndepSet C := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
    exact six_independent_neighbors_force_avoiding_nine hG hDegree hC hC6
      (fun x hx => (mem_filter.mp (hSub hx)).2.1)
  refine eight_high_cut_of_physical_avoidance hH hLow hGrade hSpokes hFloor hAvoid ?_
    (fun _ _ => independent_nine_retaining_bare_seven hG hDegree)
  intro u hu v hv huv hPair
  rcases hPair with ⟨hNonbare, hu3 | hv3⟩ | ⟨hu6, _⟩
  · exact high_pair_avoidance_of_spokes hG (by omega) hDegree hu hv huv hGrade hLow (Or.inl ⟨hNonbare, hu3⟩) hFloor
  · have hReverse : ¬ Bare G v u := fun h =>
      hNonbare ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
    obtain ⟨I, hI, hI9, hvI, huI⟩ := high_pair_avoidance_of_spokes hG (by omega) hDegree hv hu huv.symm
      hGrade hLow (Or.inl ⟨hReverse, hv3⟩) hFloor
    exact ⟨I, hI, hI9, huI, hvI⟩
  · exact high_pair_avoidance_of_spokes hG (by omega) hDegree hu hv huv hGrade hLow (Or.inr hu6) hFloor

#print axioms eight_highs_independence_nine_impossible

end Erdos151.Order67
