import Order67ThirteenHighTenSelectedMateLocalProbe

/-! The independent pair in the nonbare neighborhood of the selected-mark mate. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem thirteen_ten_selected_mate_pair_maximal
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u = 8) :
    ∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 2 ∧ G.IsIndepSet T ∧
      G.IsIndepSet
        (((Erdos151.Order67.ManyHigh.bareRow G u : Finset (Fin 67)) : Set (Fin 67)) ∪
          (T : Set (Fin 67))) ∧
      (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 10 ∧
      ∀ z ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u,
        z ∉ T → ∃ x ∈ T, G.Adj z x := by
  obtain ⟨T, hTSub, hTCard, hTInd, hUnionInd, hUnionCard⟩ :=
    thirteen_ten_high_degree_eleven_bare_eight_local_probe hG hDegree (by omega)
  have hBareRow : (Erdos151.Order67.ManyHigh.bareRow G u).card = 8 := hBare
  have hCard : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 10 := by
    rw [hUnionCard, hBare]
  refine ⟨T, hTSub, hTCard, hTInd, hUnionInd, hCard, ?_⟩
  intro z hzM hzT
  by_contra hNoAdj
  push Not at hNoAdj
  let T' : Finset (Fin 67) := insert z T
  have hTriple : G.IsIndepSet (T' : Set (Fin 67)) := by
    simpa [T'] using indep_insert_of_misses hTInd (fun x hx => hNoAdj x hx)
  have hInsertSub : T' ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u :=
    insert_subset hzM hTSub
  obtain ⟨hRow, hDisjoint⟩ :=
    Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent hTriple hInsertSub
  have hRowCard : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T').card = 11 := by
    rw [card_union_of_disjoint hDisjoint]
    simp [T', hBareRow, hTCard, hzT]
  have hBound : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T').card ≤ G.indepNum :=
    hRow.card_le_indepNum
  rw [hAlpha] at hBound
  omega

#print axioms thirteen_ten_selected_mate_pair_maximal

open Classical in
theorem thirteen_ten_selected_mate_pair_degree_split
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u ≤ 8) :
    (bareDegree G u = 8 ∧
      ∃ T : Finset (Fin 67),
        T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
        T.card = 2 ∧ G.IsIndepSet T ∧
        G.IsIndepSet
          (((Erdos151.Order67.ManyHigh.bareRow G u : Finset (Fin 67)) : Set (Fin 67)) ∪
            (T : Set (Fin 67))) ∧
        (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 10 ∧
        ∀ z ∈ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u,
          z ∉ T → ∃ x ∈ T, G.Adj z x) ∨
    (bareDegree G u ≤ 7 ∧
      ∃ T : Finset (Fin 67),
        T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
        T.card = 2 ∧ G.IsIndepSet T ∧
        G.IsIndepSet
          (((Erdos151.Order67.ManyHigh.bareRow G u : Finset (Fin 67)) : Set (Fin 67)) ∪
            (T : Set (Fin 67))) ∧
        (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card ≤ 9) := by
  by_cases hb : bareDegree G u = 8
  · exact Or.inl ⟨hb, thirteen_ten_selected_mate_pair_maximal hG hAlpha hDegree hb⟩
  · right
    have hb7 : bareDegree G u ≤ 7 := by omega
    obtain ⟨T, hTSub, hTCard, hTInd, hUnionInd, hUnionCard⟩ :=
      thirteen_ten_high_degree_eleven_bare_eight_local_probe hG hDegree hBare
    refine ⟨hb7, T, hTSub, hTCard, hTInd, hUnionInd, ?_⟩
    rw [hUnionCard]
    omega

#print axioms thirteen_ten_selected_mate_pair_degree_split

open Classical in
theorem thirteen_ten_selected_mate_nonbare_independent_bound
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} {S : Finset (Fin 67)}
    (hSub : S ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u)
    (hInd : G.IsIndepSet S) :
    S.card + bareDegree G u ≤ 10 := by
  obtain ⟨hUnionInd, hDisjoint⟩ :=
    Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent hInd hSub
  have hCard :
      (Erdos151.Order67.ManyHigh.bareRow G u ∪ S).card = bareDegree G u + S.card := by
    rw [card_union_of_disjoint hDisjoint,
      Erdos151.Order67.TwelveHighUpper.bare_row_card]
  have hBound : (Erdos151.Order67.ManyHigh.bareRow G u ∪ S).card ≤ G.indepNum :=
    hUnionInd.card_le_indepNum
  rw [hAlpha] at hBound
  omega

#print axioms thirteen_ten_selected_mate_nonbare_independent_bound

open Classical in
theorem thirteen_ten_selected_mate_bare_eight_successor_counts
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {H : Finset (Fin 67)} (hH : H.card = 13)
    {u : Fin 67} (hu : u ∈ H) (hBare : bareDegree G u = 8)
    (hSpokes : spokes G H u ≤ 7)
    {T : Finset (Fin 67)}
    (hTSub : T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u)
    (hTCard : T.card = 2) (hTInd : G.IsIndepSet T) :
    let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
    G.IsIndepSet K ∧ K.card = 10 ∧ u ∉ K ∧
      bareContacts G K u = 8 ∧
      bareContacts G (K \ H) u = spokes G H u ∧
      (K ∩ H).card = 8 - spokes G H u + (T ∩ H).card := by
  classical
  let B := Erdos151.Order67.ManyHigh.bareRow G u
  let K := B ∪ T
  obtain ⟨hKInd, hBTDisj⟩ :=
    Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent hTInd hTSub
  have hBcard : B.card = 8 := by
    simpa [B, bareDegree, Erdos151.Order67.ManyHigh.bareRow] using hBare
  have hKcard : K.card = 10 := by
    change (B ∪ T).card = 10
    rw [card_union_of_disjoint hBTDisj, hBcard, hTCard]
  have huB : u ∉ B := by
    intro huB
    exact (mem_filter.mp huB).2.1.ne rfl
  have huT : u ∉ T := by
    intro huT
    have huN := hTSub huT
    exact G.irrefl ((G.mem_neighborFinset u u).1 (mem_filter.mp huN).1)
  have huK : u ∉ K := by simp [K, huB, huT]
  have hNoBareT : T.filter (Bare G u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hxu
    exact (mem_filter.mp (hTSub hx)).2 hxu
  have hBareK : bareContacts G K u = 8 := by
    change ((B ∪ T).filter (Bare G u)).card = 8
    rw [filter_union]
    have hBareB : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hBareB, hNoBareT, union_empty]
    simpa [B, bareDegree] using hBare
  have hLowT : (T \ H).filter (Bare G u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hxu
    exact (mem_filter.mp (hTSub (mem_sdiff.mp hx).1)).2 hxu
  have hLowB : bareContacts G (B \ H) u = spokes G H u := by
    rw [bareContacts, spokes, lows]
    have hEq : (B \ H).filter (Bare G u) = (univ \ H).filter (Bare G u) := by
      ext x
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, B,
        Erdos151.Order67.ManyHigh.bareRow]
      tauto
    rw [hEq]
    rfl
  have hLowK : bareContacts G (K \ H) u = spokes G H u := by
    change (((B ∪ T) \ H).filter (Bare G u)).card = spokes G H u
    rw [sdiff_union_distrib_right, filter_union, hLowT, union_empty]
    change ((B \ H).filter (Bare G u)).card = spokes G H u
    simpa [bareContacts] using hLowB
  have hRowSplit : bareDegree G u = spokes G H u + bareContacts G H u :=
    bare_grade_spoke_split (G := G) (H := H) u
  have hHighB : (B ∩ H).card = 8 - spokes G H u := by
    have hEq : (B ∩ H).card = bareContacts G H u := by
      change ((univ.filter (Bare G u) ∩ H).card) = (H.filter (Bare G u)).card
      simp [bareContacts]
    rw [hEq]
    rw [hBare] at hRowSplit
    omega
  have hWidth : (K ∩ H).card = 8 - spokes G H u + (T ∩ H).card := by
    change ((B ∪ T) ∩ H).card = 8 - spokes G H u + (T ∩ H).card
    rw [union_inter_distrib_right, card_union_of_disjoint]
    · exact hHighB
    · exact disjoint_left.mpr (fun x hxB hxT => hBTDisj hxB hxT)
  exact ⟨by simpa [K, B] using hKInd, hKcard, huK, hBareK, hLowK, hWidth⟩

#print axioms thirteen_ten_selected_mate_bare_eight_successor_counts

end Erdos151.Order67.ElevenHighThirteen
