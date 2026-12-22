import Order67TenAnchorResidueBudget

/-! The physical edge and crossing budget for a twelve-vertex triangle-free side
inside a sparse order-seventeen (4,5)-graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem seventeen_nonneighbor_card_le_eight
    {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj] {Q T : Finset (Fin 17)}
    {x : Fin 17} (hTri : G.CliqueFreeOn (T : Set (Fin 17)) 3)
    (_hTQ : T ⊆ Q) (hxnot : x ∉ T)
    (hxNo : ∀ y ∈ T, ¬ G.Adj x y) (hGc : Gᶜ.CliqueFree 5) : T.card ≤ 8 := by
  classical
  by_contra! hcard
  obtain ⟨U, hUT, hUcard⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  let e0 : U ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hUcard)
  let f : Fin 9 ↪ Fin 17 := e0.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let J := G.comap f
  have hJtri : J.CliqueFree 3 := by
    intro V hV
    have hVG := hV.map.mono (map_comap_le f G)
    apply hTri ?_ hVG
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
    exact hUT (e0.symm i).property
  have hJfree : Jᶜ.CliqueFree 4 := by
    intro V hV
    let W := V.map f
    have hVind : J.IsIndepSet V := by
      simpa only [isClique_compl] using hV.isClique
    have hWind : G.IsIndepSet W := by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      have hij : i ≠ j := fun heq => hab (congrArg f heq)
      simpa [J] using hVind hi hj hij
    have hxW : x ∉ W := by
      intro hx
      obtain ⟨i, hi, hix⟩ := mem_map.mp hx
      have hiT : f i ∈ T := by
        simpa [f] using hUT (e0.symm i).property
      apply hxnot (hix ▸ hiT)
    have hWcomp : Gᶜ.IsClique (W : Set (Fin 17)) := by
      simpa only [isClique_compl] using hWind
    have hInsert : Gᶜ.IsClique (insert x W : Set (Fin 17)) := by
      rw [isClique_insert]
      refine ⟨hWcomp, ?_⟩
      intro y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
      have hiT : f i ∈ T := by
        simpa [f] using hUT (e0.symm i).property
      exact ⟨hxy, hxNo (f i) hiT⟩
    have hFive : (insert x W).card = 5 := by
      rw [card_insert_of_notMem hxW, card_map, hV.card_eq]
    have hInsert' : Gᶜ.IsClique ((insert x W : Finset (Fin 17)) : Set (Fin 17)) := by
      simpa only [coe_insert] using hInsert
    exact hGc (insert x W) ⟨hInsert', hFive⟩
  exact ramseyThreeFourOnNine J hJtri hJfree

open Classical in
theorem seventeen_twelve_physical_cut_input
    {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (Q : Finset (Fin 17)) (hQ : Q ⊆ univ) (hQcard : Q.card = 12)
    (hTri : G.CliqueFreeOn (Q : Set (Fin 17)) 3)
    (hEdges : G.edgeFinset.card ≤ 42) :
    let S := univ \ Q
    S.card = 5 ∧
      1 ≤ (G.induce (S : Set (Fin 17))).edgeFinset.card ∧
      (∀ x ∈ S, 4 ≤ (Q.filter (G.Adj x)).card) ∧
      (G.induce (Q : Set (Fin 17))).edgeFinset.card ≤ 21 ∧
      (G.induce (Q : Set (Fin 17))).edgeFinset.card +
        (G.induce (S : Set (Fin 17))).edgeFinset.card +
        ∑ x ∈ S, (Q.filter (G.Adj x)).card ≤ 42 := by
  classical
  dsimp only
  let S := univ \ Q
  have hScard : S.card = 5 := by
    dsimp [S]
    rw [card_sdiff_of_subset hQ, card_univ, Fintype.card_fin, hQcard]
  have hDis : Disjoint Q S := disjoint_sdiff_self_right
  have hUnion : Q ∪ S = (univ : Finset (Fin 17)) := union_sdiff_of_subset hQ
  have hSedge : 1 ≤ (G.induce (S : Set (Fin 17))).edgeFinset.card := by
    by_contra hNo
    have hNo' : (G.induce (S : Set (Fin 17))).edgeFinset.card = 0 := by omega
    have hInd : G.IsIndepSet S := by
      intro x hx y hy hxy
      intro hadj
      have hne : G.induce (S : Set (Fin 17)) ≠ ⊥ :=
        (ne_bot_iff_exists_adj).2 ⟨⟨x, hx⟩, ⟨y, hy⟩, hadj⟩
      have hn : (G.induce (S : Set (Fin 17))).edgeFinset.Nonempty :=
        edgeFinset_nonempty.mpr hne
      have hc := Finset.card_pos.mpr hn
      omega
    exact hGc S ⟨by simpa using hInd, hScard⟩
  have hCross (x : Fin 17) (hx : x ∈ S) :
      4 ≤ (Q.filter (G.Adj x)).card := by
    let T := Q.filter (fun y => ¬ G.Adj x y)
    have hTsub : T ⊆ Q := filter_subset _ _
    have hTtri : G.CliqueFreeOn (T : Set (Fin 17)) 3 := by
      intro U hUT hU
      exact hTri (hUT.trans hTsub) hU
    have hxnot : x ∉ T := by
      intro hxT
      exact (mem_sdiff.mp hx).2 (hTsub hxT)
    have hxNo : ∀ y ∈ T, ¬ G.Adj x y := by
      intro y hy
      exact (mem_filter.mp hy).2
    have hTcard : T.card ≤ 8 := by
      exact seventeen_nonneighbor_card_le_eight hTtri hTsub hxnot hxNo hGc
    have hSplit : Q = (Q.filter (G.Adj x)) ∪ T := by
      ext y
      by_cases hy : y ∈ Q
      · by_cases hadj : G.Adj x y <;> simp [T, hy, hadj]
      · simp [T, hy]
    have hTdis : Disjoint (Q.filter (G.Adj x)) T := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact (mem_filter.mp hz).2 (mem_filter.mp hy).2
    have hCount : Q.card = (Q.filter (G.Adj x)).card + T.card := by
      have hc := congrArg Finset.card hSplit
      rw [card_union_of_disjoint hTdis] at hc
      exact hc
    rw [hQcard] at hCount
    omega
  have hWhole : (G.induce ((univ : Finset (Fin 17)) : Set (Fin 17))).edgeFinset.card =
      G.edgeFinset.card := by
    exact card_edgeFinset_induce_of_support_subset (G := G)
      (s := ((univ : Finset (Fin 17)) : Set (Fin 17))) (by simp)
  have hPart0 := residue_induced_edge_partition (G := G) (R := univ) (T := Q) hQ
  have hPart : G.edgeFinset.card =
      (G.induce (Q : Set (Fin 17))).edgeFinset.card +
        (G.induce (S : Set (Fin 17))).edgeFinset.card +
        ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
    change (G.induce ((univ : Finset (Fin 17)) : Set (Fin 17))).edgeFinset.card = _ at hPart0
    rw [hWhole] at hPart0
    simpa [S] using hPart0
  have hCrossSum : 20 ≤ ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
    calc
      20 = ∑ _x ∈ S, 4 := by simp [hScard]
      _ ≤ ∑ x ∈ S, (Q.filter (G.Adj x)).card := sum_le_sum fun x hx => hCross x hx
  have hQedges : (G.induce (Q : Set (Fin 17))).edgeFinset.card ≤ 21 := by omega
  exact ⟨hScard, hSedge, hCross, hQedges, by omega⟩

end Erdos151.Order67
