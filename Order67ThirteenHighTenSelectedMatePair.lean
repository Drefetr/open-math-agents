import Order67ThirteenHighTenSelectedMateLocalProbe
import Order67TenAnchorLinkCaps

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
theorem thirteen_ten_selected_mate_bare_eight_link_size
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u = 8) :
    3 ≤ (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ∧
      (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ≤ 5 := by
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  have hCount := Erdos151.Order67.TwelveHighEleven.nonbare_ord_card (G := G) u
  have hMin : 3 ≤ M.card := by
    have hCount' : M.card + bareDegree G u = G.degree u := by simpa [M] using hCount
    rw [hBare] at hCount'
    omega
  have hTriangle := Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle hG u
  have hSmall : ∀ J ⊆ M, G.IsIndepSet J → J.card ≤ 2 := by
    intro J hJM hJ
    have hBound := thirteen_ten_selected_mate_nonbare_independent_bound hG hAlpha hJM hJ
    rw [hBare] at hBound
    omega
  have hMax : M.card ≤ 5 := Erdos151.Order67.triangleFree_independentTwo_card_le_five
    hTriangle hSmall
  exact ⟨hMin, hMax⟩

#print axioms thirteen_ten_selected_mate_bare_eight_link_size

open Classical in
theorem thirteen_ten_selected_mate_bare_seven_link_size
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u = 7) :
    4 ≤ (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ∧
      (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ≤ 8 ∧
      ∀ J ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u,
        G.IsIndepSet J → J.card ≤ 3 := by
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  have hCount := Erdos151.Order67.TwelveHighEleven.nonbare_ord_card (G := G) u
  have hMin : 4 ≤ M.card := by
    have hCount' : M.card + bareDegree G u = G.degree u := by simpa [M] using hCount
    rw [hBare] at hCount'
    omega
  have hSmall : ∀ J ⊆ M, G.IsIndepSet J → J.card ≤ 3 := by
    intro J hJM hJ
    have hBound := thirteen_ten_selected_mate_nonbare_independent_bound hG hAlpha hJM hJ
    rw [hBare] at hBound
    omega
  have hTriangle := Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle hG u
  have hMax : M.card ≤ 8 := Erdos151.Order67.triangleFree_independentThree_card_le_eight
    hTriangle hSmall
  exact ⟨hMin, hMax, hSmall⟩

#print axioms thirteen_ten_selected_mate_bare_seven_link_size

open Classical in
theorem thirteen_ten_selected_mate_bare_seven_link_split
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u w : Fin 67} (hDegree : 11 ≤ G.degree u) (hBare : bareDegree G u = 7)
    (hUW : Bare G u w) :
    (∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 3 ∧ G.IsIndepSet T ∧
      let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
      G.IsIndepSet K ∧ K.card = 10 ∧ w ∈ K ∧ u ∉ K) ∨
    (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ≤ 5 := by
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  by_cases hTriple : ∃ T : Finset (Fin 67), T ⊆ M ∧ T.card = 3 ∧ G.IsIndepSet T
  · rcases hTriple with ⟨T, hTM, hT3, hTInd⟩
    left
    have hRowCard : (Erdos151.Order67.ManyHigh.bareRow G u).card = 7 := by
      calc
        (Erdos151.Order67.ManyHigh.bareRow G u).card = bareDegree G u := rfl
        _ = 7 := hBare
    have hB : w ∈ Erdos151.Order67.ManyHigh.bareRow G u := by
      change w ∈ univ.filter (Bare G u)
      exact mem_filter.mpr ⟨mem_univ _, hUW⟩
    have huB : u ∉ Erdos151.Order67.ManyHigh.bareRow G u := by
      intro huB
      exact (mem_filter.mp huB).2.1.ne rfl
    have huT : u ∉ T := by
      intro huT
      exact G.irrefl ((G.mem_neighborFinset u u).1 (mem_filter.mp (hTM huT)).1)
    obtain ⟨hKInd, hDisjoint⟩ :=
      Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent hTInd hTM
    have hKCard : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 10 := by
      rw [card_union_of_disjoint hDisjoint, hRowCard, hT3]
    refine ⟨T, hTM, hT3, hTInd, hKInd, hKCard, mem_union_left _ hB, ?_⟩
    simpa [mem_union, huB, huT]
  · right
    have hSmall : ∀ J ⊆ M, G.IsIndepSet J → J.card ≤ 2 := by
      intro J hJM hJ
      by_contra hLarge
      obtain ⟨J', hJ'J, hJ'3⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
      have hJ'M : J' ⊆ M := hJ'J.trans hJM
      have hJ'Ind : G.IsIndepSet J' := hJ.mono hJ'J
      exact hTriple ⟨J', hJ'M, hJ'3, hJ'Ind⟩
    exact Erdos151.Order67.triangleFree_independentTwo_card_le_five
      (Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle hG u) hSmall

#print axioms thirteen_ten_selected_mate_bare_seven_link_split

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
    calc
      B.card = bareDegree G u := rfl
      _ = 8 := hBare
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
    exact hBcard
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
    have hDiff : (B ∪ T) \ H = (B \ H) ∪ (T \ H) := by
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
    change (((B ∪ T) \ H).filter (Bare G u)).card = spokes G H u
    rw [hDiff, filter_union, hLowT, union_empty]
    simpa [bareContacts] using hLowB
  have hRowSplit : bareDegree G u = spokes G H u + bareContacts G H u :=
    bare_grade_spoke_split (G := G) (H := H) u
  have hHighB : (B ∩ H).card = 8 - spokes G H u := by
    have hEqSet : B ∩ H = H.filter (Bare G u) := by
      ext x
      simp [B, Erdos151.Order67.ManyHigh.bareRow, and_comm]
    have hEq : (B ∩ H).card = bareContacts G H u := by
      rw [hEqSet, bareContacts]
    rw [hEq]
    rw [hBare] at hRowSplit
    omega
  have hWidth : (K ∩ H).card = 8 - spokes G H u + (T ∩ H).card := by
    change ((B ∪ T) ∩ H).card = 8 - spokes G H u + (T ∩ H).card
    have hDis : Disjoint (B ∩ H) (T ∩ H) := disjoint_left.mpr (by
      intro x hxB hxT
      exact (Finset.disjoint_left.mp hBTDisj) (mem_inter.mp hxB).1 (mem_inter.mp hxT).1)
    rw [union_inter_distrib_right, card_union_of_disjoint hDis, hHighB]
  exact ⟨by simpa [K, B] using hKInd, hKcard, huK, hBareK, hLowK, hWidth⟩

#print axioms thirteen_ten_selected_mate_bare_eight_successor_counts

open Classical in
theorem thirteen_ten_selected_mate_successor_terminal_slack
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {H : Finset (Fin 67)}
    (hAlpha : G.indepNum = 10) (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5)
    (hH : H.card = 13) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {u : Fin 67} (hu : u ∈ H \ K)
    {b : ℕ} (hb : 2 ≤ b) (hRetained : bareContacts G K u = b)
    (hLowRetained : bareContacts G (K \ H) u = spokes G H u) :
    63 ≤ effective G K ∧
      61 + b ≤ ∑ x ∈ K, bareDegree G x ∧
      (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
        Erdos151.Order67.ManyHigh.markedShortage G H K u ≤ 13 - spokes G H u := by
  let ctx : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, fun x hx => (hSpokes x hx).trans (by omega)⟩
  have hLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  have hEff : 63 ≤ effective G K := by simpa [effective] using hFloor
  have hCenter := Erdos151.Order67.TwelveHighEleven.centered_excess hK (mem_sdiff.mp hu).2
  rw [hRetained] at hCenter
  have hRaw : 61 + b ≤ ∑ x ∈ K, bareDegree G x := by
    have hRaw' : 63 + (b - 2) ≤ ∑ x ∈ K, bareDegree G x := le_trans (by omega) hCenter
    omega
  have hMarked := ctx.marked_budget hK hu
  have hBudget :
      Erdos151.Order67.ManyHigh.spokeDeficit G H K +
        Erdos151.Order67.ManyHigh.markedShortage G H K u ≤
          13 + (K ∩ H).card - spokes G H u := by
    change effective G K + bareContacts G (K \ H) u +
      Erdos151.Order67.ManyHigh.spokeDeficit G H K +
      Erdos151.Order67.ManyHigh.markedShortage G H K u ≤
      5 * K.card + 2 * H.card + (K ∩ H).card at hMarked
    rw [hK10, hH, hLowRetained] at hMarked
    have hMarked' := hMarked
    omega
  have hDeficit :
      Erdos151.Order67.ManyHigh.spokeDeficit G H K =
        (∑ x ∈ K ∩ H, (7 - spokes G H x)) + (K ∩ H).card := by
    unfold Erdos151.Order67.ManyHigh.spokeDeficit
    have hEach : ∀ x ∈ K ∩ H,
        8 - spokes G H x = (7 - spokes G H x) + 1 := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hxCap := hSpokes x hxH
      omega
    calc
      (∑ x ∈ K ∩ H, (8 - spokes G H x)) =
          ∑ x ∈ K ∩ H, ((7 - spokes G H x) + 1) := by
        exact sum_congr rfl (fun x hx => hEach x hx)
      _ = (∑ x ∈ K ∩ H, (7 - spokes G H x)) + (K ∩ H).card := by simp [sum_add_distrib]
  rw [hDeficit] at hBudget
  exact ⟨hFloor, hRaw, by omega⟩

#print axioms thirteen_ten_selected_mate_successor_terminal_slack

open Classical in
theorem thirteen_ten_selected_mate_bare_eight_full_successor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {H : Finset (Fin 67)}
    (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hUdegree : 11 ≤ G.degree u) (hUbare : bareDegree G u = 8)
    (hUW : Bare G u w) :
    ∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 2 ∧ G.IsIndepSet T ∧
      let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
      G.IsIndepSet K ∧ K.card = 10 ∧ u ∉ K ∧ w ∈ K ∧
        bareContacts G K u = 8 ∧
        bareContacts G (K \ H) u = spokes G H u ∧
        (K ∩ H).card = 8 - spokes G H u + (T ∩ H).card ∧
        69 ≤ ∑ x ∈ K, bareDegree G x ∧
        (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
          Erdos151.Order67.ManyHigh.markedShortage G H K u ≤ 13 - spokes G H u := by
  obtain ⟨T, hTSub, hTCard, hTInd, _, _⟩ :=
    thirteen_ten_high_degree_eleven_bare_eight_local_probe hG hUdegree (by omega)
  have hCounts := thirteen_ten_selected_mate_bare_eight_successor_counts
    hG hAlpha hH hu hUbare (hSpokes u hu) hTSub hTCard hTInd
  obtain ⟨hKInd, hK10, huK, hContacts, hLowContacts, hWidth⟩ := hCounts
  have hwK : w ∈ Erdos151.Order67.ManyHigh.bareRow G u ∪ T := by
    apply mem_union_left
    change w ∈ univ.filter (Bare G u)
    exact mem_filter.mpr ⟨mem_univ _, hUW⟩
  have hSlack := thirteen_ten_selected_mate_successor_terminal_slack
    hG hNo14 hAlpha hLow hH hSpokes hKInd hK10 (mem_sdiff.mpr ⟨hu, huK⟩)
    (b := 8) (by omega) hContacts hLowContacts
  rcases hSlack with ⟨_, hRaw', hMarked⟩
  have hRaw : 69 ≤ ∑ x ∈ Erdos151.Order67.ManyHigh.bareRow G u ∪ T, bareDegree G x := by
    simpa using hRaw'
  refine ⟨T, hTSub, hTCard, hTInd, hKInd, hK10, huK, hwK, hContacts, hLowContacts,
    hWidth, hRaw, hMarked⟩

#print axioms thirteen_ten_selected_mate_bare_eight_full_successor

open Classical in
theorem thirteen_ten_selected_mate_bare_eight_width_floor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {H : Finset (Fin 67)}
    (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hHighGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hUdegree : 11 ≤ G.degree u) (hUbare : bareDegree G u = 8)
    (hUW : Bare G u w) :
    ∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 2 ∧ G.IsIndepSet T ∧
      let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
      G.IsIndepSet K ∧ K.card = 10 ∧ u ∉ K ∧ w ∈ K ∧
        bareContacts G K u = 8 ∧
        bareContacts G (K \ H) u = spokes G H u ∧
        5 ≤ (K ∩ H).card ∧
        19 + 5 * (K ∩ H).card ≤ ∑ x ∈ K ∩ H, bareDegree G x ∧
        (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card ∧
        (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
          Erdos151.Order67.ManyHigh.markedShortage G H K u ≤ 13 - spokes G H u := by
  obtain ⟨T, hTSub, hTCard, hTInd, hKInd, hK10, huK, hwK, hContacts,
      hLowContacts, hWidth, hRaw, hMarked⟩ :=
    thirteen_ten_selected_mate_bare_eight_full_successor
      hG hNo14 hAlpha hLow hH hSpokes hu hw hUdegree hUbare hUW
  let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
  have hLowSum : (∑ x ∈ K \ H, bareDegree G x) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := K \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hHighSum : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := K ∩ H) fun x hx => hHighGrade x (mem_inter.mp hx).2)
  have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  change (∑ x ∈ K \ (K ∩ H), bareDegree G x) +
      (∑ x ∈ K ∩ H, bareDegree G x) = ∑ x ∈ K, bareDegree G x at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hCards := card_sdiff_add_card_inter K H
  have hRaw' : 69 ≤ (∑ x ∈ K \ H, bareDegree G x) +
      (∑ x ∈ K ∩ H, bareDegree G x) := by
    rw [← hSplit] at hRaw
    exact hRaw
  have hKcard' : K.card = 10 := by simpa [K] using hK10
  have hCards' : (K \ H).card + (K ∩ H).card = 10 := by omega
  have hGradeSum : 19 + 5 * (K ∩ H).card ≤ ∑ x ∈ K ∩ H, bareDegree G x := by
    omega
  have hWidth' : 5 ≤ (K ∩ H).card := by omega
  refine ⟨T, hTSub, hTCard, hTInd, hKInd, hK10, huK, hwK, hContacts,
    hLowContacts, hWidth', hGradeSum, hHighSum, hMarked⟩

#print axioms thirteen_ten_selected_mate_bare_eight_width_floor

open Classical in
theorem thirteen_ten_selected_mate_bare_eight_width_five_exact
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {H : Finset (Fin 67)}
    (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hHighGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hUdegree : 11 ≤ G.degree u) (hUbare : bareDegree G u = 8)
    (hWbare : bareDegree G w = 8) (hUW : Bare G u w) :
    ∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 2 ∧ G.IsIndepSet T ∧
      let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
      G.IsIndepSet K ∧ K.card = 10 ∧ u ∉ K ∧ w ∈ K ∧
        bareContacts G K u = 8 ∧
        bareContacts G (K \ H) u = spokes G H u ∧
        5 ≤ (K ∩ H).card ∧
        19 + 5 * (K ∩ H).card ≤ ∑ x ∈ K ∩ H, bareDegree G x ∧
        (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card ∧
        ((∑ x ∈ K ∩ H, (7 - spokes G H x)) +
          Erdos151.Order67.ManyHigh.markedShortage G H K u ≤ 13 - spokes G H u) ∧
        ((K ∩ H).card = 5 → (∑ x ∈ K ∩ H, bareDegree G x) = 44) ∧
        ((K ∩ H).card = 5 → ∀ x ∈ (K ∩ H).erase w, bareDegree G x = 9) := by
  obtain ⟨T, hTsub, hTcard, hTind, hKInd, hK10, huK, hwK, hContacts,
      hLowContacts, hWidth, hGrade, hUpper, hMarked⟩ :=
    thirteen_ten_selected_mate_bare_eight_width_floor
      hG hNo14 hAlpha hLow hH hSpokes hHighGrade hu hw hUdegree hUbare hUW
  let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
  have hW : w ∈ K ∩ H := mem_inter.mpr ⟨hwK, hw⟩
  have hExact : (K ∩ H).card = 5 →
      (∑ x ∈ K ∩ H, bareDegree G x) = 44 := by
    intro hFive
    have hEraseCard : ((K ∩ H).erase w).card = 4 := by
      rw [card_erase_of_mem hW]
      omega
    have hEraseUpper : (∑ x ∈ (K ∩ H).erase w, bareDegree G x) ≤ 9 * 4 := by
      have h := sum_le_sum (s := (K ∩ H).erase w) (fun x hx =>
        hHighGrade x ((mem_inter.mp (mem_of_mem_erase hx)).2))
      simpa [Nat.mul_comm, hEraseCard] using h
    have hSplit := sum_erase_add (K ∩ H) (fun x => bareDegree G x) hW
    have hSplit' : (∑ x ∈ K ∩ H, bareDegree G x) =
        bareDegree G w + ∑ x ∈ (K ∩ H).erase w, bareDegree G x := by
      simpa [add_comm] using hSplit.symm
    have hLower := hGrade
    rw [hFive] at hLower
    have hTotalUpper : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 44 := by
      rw [hSplit', hWbare]
      omega
    have hLower' : 44 ≤
        (∑ x ∈ K ∩ H, bareDegree G x) := by simpa [K] using hLower
    have hUpper' :
        (∑ x ∈ K ∩ H, bareDegree G x) ≤ 44 := by simpa [K] using hTotalUpper
    omega
  have hOthers : (K ∩ H).card = 5 →
      ∀ x ∈ (K ∩ H).erase w, bareDegree G x = 9 := by
    intro hFive x hx
    have hEraseCard : ((K ∩ H).erase w).card = 4 := by
      rw [card_erase_of_mem hW]
      omega
    have hSumExact := hExact hFive
    have hSplit := sum_erase_add (K ∩ H) (fun x => bareDegree G x) hW
    have hSumErased :
        (∑ y ∈ (K ∩ H).erase w, bareDegree G y) = 36 := by
      have hSplit' : (∑ y ∈ K ∩ H, bareDegree G y) =
          bareDegree G w + ∑ y ∈ (K ∩ H).erase w, bareDegree G y := by
        simpa [add_comm] using hSplit.symm
      rw [hSumExact, hWbare] at hSplit'
      omega
    have hxH : x ∈ H := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hRestCard : (((K ∩ H).erase w).erase x).card = 3 := by
      rw [card_erase_of_mem hx, hEraseCard]
    have hRestUpper :
        (∑ y ∈ ((K ∩ H).erase w).erase x, bareDegree G y) ≤ 9 * 3 := by
      have h := sum_le_sum (s := ((K ∩ H).erase w).erase x)
        (fun y hy => hHighGrade y
          ((mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hy))).2))
      simpa [Nat.mul_comm, hRestCard] using h
    have hSplitX := sum_erase_add ((K ∩ H).erase w)
      (fun y => bareDegree G y) hx
    have hSplitX' :
        (∑ y ∈ (K ∩ H).erase w, bareDegree G y) =
          bareDegree G x + ∑ y ∈ ((K ∩ H).erase w).erase x, bareDegree G y := by
      simpa [add_comm] using hSplitX.symm
    have hxUpper := hHighGrade x hxH
    omega
  refine ⟨T, hTsub, hTcard, hTind, hKInd, hK10, huK, hwK, hContacts,
    hLowContacts, hWidth, hGrade, hUpper, hMarked, hExact, hOthers⟩

#print axioms thirteen_ten_selected_mate_bare_eight_width_five_exact

open Classical in
theorem thirteen_ten_selected_mate_row_plus_nonbare_retains_low_spokes
    {H : Finset (Fin 67)} {u : Fin 67} {T : Finset (Fin 67)}
    (hSub : T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u) :
    let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
    bareContacts G (K \ H) u = spokes G H u := by
  classical
  let B := Erdos151.Order67.ManyHigh.bareRow G u
  let K := B ∪ T
  have hLowT : (T \ H).filter (Bare G u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hxu
    exact (mem_filter.mp (hSub (mem_sdiff.mp hx).1)).2 hxu
  have hLowB : bareContacts G (B \ H) u = spokes G H u := by
    rw [bareContacts, spokes, lows]
    have hEq : (B \ H).filter (Bare G u) = (univ \ H).filter (Bare G u) := by
      ext x
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, B,
        Erdos151.Order67.ManyHigh.bareRow]
      tauto
    rw [hEq]
    rfl
  have hDiff : (B ∪ T) \ H = (B \ H) ∪ (T \ H) := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  change (((B ∪ T) \ H).filter (Bare G u)).card = spokes G H u
  rw [hDiff, filter_union, hLowT, union_empty]
  simpa [bareContacts] using hLowB

#print axioms thirteen_ten_selected_mate_row_plus_nonbare_retains_low_spokes

open Classical in
theorem thirteen_ten_selected_mate_bare_seven_triple_terminal
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {H : Finset (Fin 67)}
    (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {u w : Fin 67} (hu : u ∈ H) (hDegree : 11 ≤ G.degree u)
    (hBare : bareDegree G u = 7) (hUW : Bare G u w) :
    (∃ T : Finset (Fin 67),
      T ⊆ Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u ∧
      T.card = 3 ∧ G.IsIndepSet T ∧
      let K := Erdos151.Order67.ManyHigh.bareRow G u ∪ T
      G.IsIndepSet K ∧ K.card = 10 ∧ w ∈ K ∧ u ∉ K ∧
        bareContacts G (K \ H) u = spokes G H u ∧
        68 ≤ ∑ x ∈ K, bareDegree G x ∧
        (∑ x ∈ K ∩ H, (7 - spokes G H x)) +
          Erdos151.Order67.ManyHigh.markedShortage G H K u ≤ 13 - spokes G H u) ∨
    (Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u).card ≤ 5 := by
  have hSplit := thirteen_ten_selected_mate_bare_seven_link_split
    hG hAlpha hDegree hBare hUW
  rcases hSplit with hTriple | hSmall
  · rcases hTriple with ⟨T, hTSub, hT3, hTInd, hKInd, hK10, hwK, huK⟩
    left
    have hKrow : bareContacts G (Erdos151.Order67.ManyHigh.bareRow G u ∪ T) u = 7 := by
      have hNoBareT : T.filter (Bare G u) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hxu
        exact (mem_filter.mp (hTSub hx)).2 hxu
      rw [bareContacts, filter_union]
      have hB : (Erdos151.Order67.ManyHigh.bareRow G u).filter (Bare G u) =
          Erdos151.Order67.ManyHigh.bareRow G u := by
        apply filter_eq_self.mpr
        intro x hx
        exact (mem_filter.mp hx).2
      rw [hB, hNoBareT, union_empty]
      calc
        (Erdos151.Order67.ManyHigh.bareRow G u).card = bareDegree G u := rfl
        _ = 7 := hBare
    have hLowK := thirteen_ten_selected_mate_row_plus_nonbare_retains_low_spokes
      (H := H) hTSub
    have hSlack := thirteen_ten_selected_mate_successor_terminal_slack
      hG hNo14 hAlpha hLow hH hSpokes hKInd hK10 (mem_sdiff.mpr ⟨hu, huK⟩)
      (b := 7) (by omega) hKrow hLowK
    rcases hSlack with ⟨_, hRaw, hMarked⟩
    refine ⟨T, hTSub, hT3, hTInd, ?_⟩
    dsimp only
    refine ⟨hKInd, hK10, hwK, huK, hLowK, ?_, hMarked⟩
    omega
  · exact Or.inr hSmall

#print axioms thirteen_ten_selected_mate_bare_seven_triple_terminal

end Erdos151.Order67.ElevenHighThirteen
