import Order67NineAnchorPhysicalBudget

/-! An elementary density bound for a 29-vertex four-clique-free residue
with independence number at most four. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- An independent four in a root's nonneighbors would extend to five. -/
theorem four_five_root_nonneighbors_independence_le_three {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hGc : Gᶜ.CliqueFree 5) (v : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Gᶜ.neighborFinset v) (hInd : G.IsIndepSet S) : S.card ≤ 3 := by
  by_contra! h
  obtain ⟨T, hTS, hCard⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hTInd := hInd.mono (coe_subset.mpr hTS)
  have hCl : Gᶜ.IsNClique 4 T := ⟨by simpa only [isClique_compl] using hTInd, hCard⟩
  exact hGc _ (hCl.insert (a := v) fun x hx => (Gᶜ.mem_neighborFinset _ _).mp (hS (hTS hx)))

private theorem degree_at_least_eleven {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin 29) : 11 ≤ G.degree v := by
  have h := clique_free_independence_three_card_le_seventeen hG
    (T := Gᶜ.neighborFinset v)
    (fun _ hS hInd => four_five_root_nonneighbors_independence_le_three hGc v hS hInd)
  rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin] at h
  omega

private theorem min_degree_nonadjacent_codegree_le_three {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {v w : Fin 29}
    (hv : G.degree v = 11) (hw : G.degree w = 11) (hne : v ≠ w) (hAdj : ¬ G.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 3 := by
  let S := Gᶜ.neighborFinset v
  let W := S ∩ Gᶜ.neighborFinset w
  have hwS : w ∈ S := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨hne, hAdj⟩)
  have hS : S.card = 17 := by
    change (Gᶜ.neighborFinset v).card = 17
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hTri : Gᶜ.CliqueFreeOn (W : Set (Fin 29)) 3 := by
    intro T hTW hT
    have hCl := hT.insert (a := w) fun x hx => (Gᶜ.mem_neighborFinset _ _).mp (mem_inter.mp (hTW hx)).2
    have hSub : insert w T ⊆ S :=
      insert_subset hwS fun x hx => (mem_inter.mp (hTW hx)).1
    have hSmall := four_five_root_nonneighbors_independence_le_three hGc v hSub
      (by simpa only [isClique_compl] using hCl.1)
    rw [hCl.2] at hSmall
    omega
  have hW := card_le_eight_of_triangle_free_on ramseyThreeFourOnNine
    (by simpa only [compl_compl] using hG) hTri
  have hPart : S.filter (fun x => ¬ G.Adj w x) = insert w W := by
    ext x
    by_cases hx : x = w
    · subst x
      simp [hwS]
    · have hne' : w ≠ x := Ne.symm hx
      simp [W, hx, hne', compl_adj]
  have hOut : w ∉ W := by simp [W]
  have hCount := card_filter_add_card_filter_not (s := S) (G.Adj w)
  rw [hPart, card_insert_of_notMem hOut, hS] at hCount
  let A := S.filter (G.Adj w)
  let B := G.neighborFinset v ∩ G.neighborFinset w
  have hDis : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
    ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp (mem_filter.mp hxA).1)).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hxB).1)
  have hSub : A ∪ B ⊆ G.neighborFinset w := by
    intro x hx
    rcases mem_union.mp hx with hxA | hxB
    · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hxA).2
    · exact (mem_inter.mp hxB).2
  have hUpper := card_mono hSub
  rw [card_union_of_disjoint hDis, G.card_neighborFinset_eq_degree, hw] at hUpper
  change A.card + (W.card + 1) = 17 at hCount
  change B.card ≤ 3
  omega

private theorem four_unions_card_ge {α : Type*} [DecidableEq α] (A B C D : Finset α)
    (ha : A.card = 11) (hb : B.card = 11) (hc : C.card = 11) (hd : D.card = 11)
    (hab : (A ∩ B).card ≤ 3) (hac : (A ∩ C).card ≤ 3) (had : (A ∩ D).card ≤ 3)
    (hbc : (B ∩ C).card ≤ 3) (hbd : (B ∩ D).card ≤ 3) (hcd : (C ∩ D).card ≤ 3) :
    26 ≤ (((A ∪ B) ∪ C) ∪ D).card := by
  have hAB := card_union_add_card_inter A B
  have hABC := card_union_add_card_inter (A ∪ B) C
  have hABCD := card_union_add_card_inter ((A ∪ B) ∪ C) D
  have hC : ((A ∪ B) ∩ C).card ≤ 6 := by
    rw [union_inter_distrib_right]
    have h := card_union_le (A ∩ C) (B ∩ C)
    omega
  have hD : (((A ∪ B) ∪ C) ∩ D).card ≤ 9 := by
    simp only [union_inter_distrib_right]
    have h₁ := card_union_le (A ∩ D) (B ∩ D)
    have h₂ := card_union_le ((A ∩ D) ∪ (B ∩ D)) (C ∩ D)
    omega
  omega

theorem residual_twenty_nine_edges_ge_166 {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 166 ≤ G.edgeFinset.card := by
  by_contra! hLimit
  let L := univ.filter fun v : Fin 29 => G.degree v = 11
  have hMin (v : Fin 29) := degree_at_least_eleven hG hGc v
  have hLower : (∑ v : Fin 29, if G.degree v = 11 then (11 : Nat) else 12) ≤
      ∑ v : Fin 29, G.degree v :=
    sum_le_sum fun v _ => by have h := hMin v; split <;> omega
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, G.sum_degrees_eq_twice_card_edges] at hLower
  have hSplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin 29))) (fun v => G.degree v = 11)
  rw [card_univ, Fintype.card_fin] at hSplit
  have hLarge : 18 ≤ L.card := by
    change L.card * 11 + (univ.filter fun v : Fin 29 => G.degree v ≠ 11).card * 12 ≤
      2 * G.edgeFinset.card at hLower
    change L.card + (univ.filter fun v : Fin 29 => G.degree v ≠ 11).card = 29 at hSplit
    omega
  have hExists : ∃ T ⊆ L, T.card = 4 ∧ G.IsIndepSet T := by
    by_contra! hMissing
    have hSmall (S : Finset (Fin 29)) (hSL : S ⊆ L) (hInd : G.IsIndepSet S) : S.card ≤ 3 := by
      by_contra! h
      obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
      exact hMissing T (hTS.trans hSL) hT (hInd.mono (coe_subset.mpr hTS))
    have h := clique_free_independence_three_card_le_seventeen hG hSmall
    omega
  obtain ⟨T, hTL, hCard, hInd⟩ := hExists
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let N (i : Fin 4) := G.neighborFinset (e i).val
  have hD (i : Fin 4) : G.degree (e i).val = 11 :=
    (mem_filter.mp (hTL (e i).property)).2
  have hN (i : Fin 4) : (N i).card = 11 := by simpa [N] using hD i
  have hPair (i j : Fin 4) (hne : i ≠ j) : (N i ∩ N j).card ≤ 3 := by
    have hne' : (e i).val ≠ (e j).val := Subtype.val_injective.ne (e.injective.ne hne)
    exact min_degree_nonadjacent_codegree_le_three hG hGc (hD i) (hD j) hne'
      (hInd (e i).property (e j).property hne')
  have hSix := four_unions_card_ge (N 0) (N 1) (N 2) (N 3) (hN 0) (hN 1) (hN 2) (hN 3)
    (hPair 0 1 (by decide)) (hPair 0 2 (by decide)) (hPair 0 3 (by decide))
    (hPair 1 2 (by decide)) (hPair 1 3 (by decide)) (hPair 2 3 (by decide))
  have hMiss (i : Fin 4) : N i ⊆ univ \ T := by
    intro x hx
    have hAdj : G.Adj (e i).val x := (G.mem_neighborFinset _ _).mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun hxT => hInd (e i).property hxT hAdj.ne hAdj⟩
  have hSub : (((N 0 ∪ N 1) ∪ N 2) ∪ N 3) ⊆ univ \ T :=
    union_subset (union_subset (union_subset (hMiss 0) (hMiss 1)) (hMiss 2)) (hMiss 3)
  have hOut : (univ \ T).card = 25 := by simp [card_sdiff, hCard]
  have hUpper := card_mono hSub
  omega

open Classical in
/-- Relabel the actual residue as a graph with no four-clique or independent five-set. -/
theorem nine_anchor_actual_residue_iso {n : Nat}
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (TwelveAnchorFloor.residue (G := G) I).card = n) :
    ∃ B : SimpleGraph (Fin n), B.CliqueFree 4 ∧ Bᶜ.CliqueFree 5 ∧
      Nonempty (B ≃g G.induce (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67))) := by
  let R := TwelveAnchorFloor.residue (G := G) I
  let e : Fin n ≃ R := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hOrder)).symm
  let f : Fin n ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (R : Set (Fin 67))).comap e
  have hB : B = G.comap f := rfl
  have hCl : B.CliqueFree 4 := hG.comap (hB.symm ▸ (SimpleGraph.Embedding.comap f G).isContained)
  have hCo : Bᶜ.CliqueFree 5 := by
    intro S hS
    have hSInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hInd : G.IsIndepSet (S.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hSInd hu hv (fun h => hne (congrArg f h)) hxy
    have hSub : S.map f ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact (e u).property
    have hSmall := nine_anchor_residue_independence_le_four hNo14 hI hSize hSub hInd
    rw [card_map, hS.2] at hSmall
    omega
  exact ⟨B, hCl, hCo, ⟨Iso.comap e _⟩⟩

open Classical in
/-- Relabel the actual residue to apply a `(4,5)` density bound. -/
theorem nine_anchor_actual_residue_edge_floor {n bound : Nat}
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (TwelveAnchorFloor.residue (G := G) I).card = n)
    (hEdges : ∀ (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → bound ≤ B.edgeFinset.card) :
    bound ≤ (G.induce (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67))).edgeFinset.card := by
  obtain ⟨B, hCl, hCo, ⟨hIso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  exact (hEdges B hCl hCo).trans_eq hIso.card_edgeFinset_eq

open Classical in
theorem nine_anchor_actual_twenty_nine_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hOrder : (TwelveAnchorFloor.residue (G := G) I).card = 29) :
    166 ≤ (G.induce (TwelveAnchorFloor.residue (G := G) I : Set (Fin 67))).edgeFinset.card :=
  nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_nine_edges_ge_166)

end Erdos151.Order67
