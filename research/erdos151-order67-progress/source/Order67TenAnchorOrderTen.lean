import Order67TenAnchorSizeTwoCost

/-! An untouched eight-set cannot fit in the ten-vertex residual rows. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- With eight vertices and independence at most two, each vertex has at
least four neighbors because its nonneighbors form a clique. -/
theorem eight_degree_of_independent_two {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hV : Fintype.card V = 8)
    (hCl : B.CliqueFree 4) (hInd : ∀ S : Finset V, B.IsIndepSet S → S.card ≤ 2) (v : V) :
    4 ≤ B.degree v := by
  have hTri : Bᶜ.CliqueFree 3 := by
    intro S hS
    have hi : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hc := hInd S hi
    rw [hS.2] at hc
    omega
  have hNeigh : B.IsClique (Bᶜ.neighborFinset v : Set V) := by
    simpa only [← isClique_compl, compl_compl, coe_neighborFinset] using
      Bᶜ.isIndepSet_neighborSet_of_triangleFree hTri v
  have hBound : (Bᶜ.neighborFinset v).card ≤ 3 := by
    by_contra! hBig
    obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq (show 4 ≤ (Bᶜ.neighborFinset v).card by omega)
    exact hCl S ⟨hNeigh.subset hS, hFour⟩
  rw [Bᶜ.card_neighborFinset_eq_degree, B.degree_compl, hV] at hBound
  omega

theorem eight_dense_of_independent_two {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hV : Fintype.card V = 8)
    (hCl : B.CliqueFree 4) (hInd : ∀ S : Finset V, B.IsIndepSet S → S.card ≤ 2) :
    16 ≤ B.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => eight_degree_of_independent_two B hV hCl hInd v)
  rw [sum_const, smul_eq_mul, card_univ, hV, B.sum_degrees_eq_twice_card_edges] at h
  omega

open Classical in
theorem ten_anchor_size_two_small_residue_cross_cost {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hR : (residue (G := G) I).card = 10)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 15) :
    3 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 7 := by
    by_contra! hBig
    obtain ⟨W, hW, hEight⟩ := exists_subset_card_eq (show 8 ≤ T.card by omega)
    have hWR : W ⊆ R := hW.trans fun _ hz => (mem_tenAnchorUntouched.mp hz).1
    let J := G.induce (W : Set (Fin 67))
    let f : J ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
    have hInd (S : Finset W) (hS : J.IsIndepSet S) : S.card ≤ 2 := by
      let V := S.map f.toEmbedding
      have hV : G.IsIndepSet V := by
        intro x hx y hy hne hxy
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        exact hS hi hj (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
      have hVT : V ⊆ T := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact hW i.property
      simpa [V] using ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo V hVT hV
    have hFloor := eight_dense_of_independent_two J (by simpa using hEight) (hG.comap f.isContained) hInd
    let incl : J ↪g G.induce (R : Set (Fin 67)) := G.induceHomOfLE (Finset.coe_subset.mpr hWR)
    have hLe : J.edgeFinset.card ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card := by
      simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using Fintype.card_le_of_embedding incl.mapEdgeSet
    change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 15 at hEdges
    omega
  have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at h
  change R.card = 10 at hR
  change 3 ≤ crossContacts (G := G) I R a
  omega

end Erdos151.Order67
