import Order67TenAnchorOrderTen

/-! The eleven-vertex tight residue splits into an eight-set and a triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
private theorem nonadjacent_pair_crosses_eight {R T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hInd : ∀ S ⊆ R, G.IsIndepSet S → S.card ≤ 3)
    (hT : T ⊆ R) (hEight : T.card = 8) (hx : x ∈ R \ T) (hy : y ∈ R \ T)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    5 ≤ (T.filter (G.Adj x)).card + (T.filter (G.Adj y)).card := by
  classical
  let A := T.filter (G.Adj x)
  let B := T.filter (G.Adj y)
  let M := T.filter fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z
  have hMCl : G.IsClique (M : Set (Fin 67)) := by
    intro u hu v hv huv
    by_contra hMissing
    let X : Finset (Fin 67) := {x, y}
    let Y : Finset (Fin 67) := {u, v}
    have hXT : Disjoint X T := by
      apply Finset.disjoint_left.mpr
      intro w hw ht
      simp only [X, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_sdiff.mp hx).2 ht
      · exact (mem_sdiff.mp hy).2 ht
    obtain ⟨huT, hxu, hyu⟩ := mem_filter.mp hu
    obtain ⟨hvT, hxv, hyv⟩ := mem_filter.mp hv
    have hXR : X ⊆ R := insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)
    have hYT : Y ⊆ T := insert_subset huT (singleton_subset_iff.mpr hvT)
    have hIC : G.IsIndepSet (X ∪ Y : Finset (Fin 67)) := by
      intro a ha b hb hne' hab
      simp only [mem_coe, mem_union, X, Y, mem_insert, mem_singleton] at ha hb
      rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with (rfl | rfl) | (rfl | rfl) <;>
        first | exact hne' rfl | exact hxy hab | exact hxy hab.symm | exact hMissing hab |
          exact hMissing hab.symm | exact hxu hab | exact hxu hab.symm | exact hyu hab |
          exact hyu hab.symm | exact hxv hab | exact hxv hab.symm | exact hyv hab | exact hyv hab.symm
    have hCard := hInd _ (union_subset hXR (hYT.trans hT)) hIC
    rw [card_union_of_disjoint (hXT.mono_right hYT), show X.card = 2 by simp [X, hne],
      show Y.card = 2 by simp [Y, huv]] at hCard
    omega
  have hM : M.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨Q, hQ, hFour⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
    exact hG Q ⟨hMCl.subset hQ, hFour⟩
  have hCover : T ⊆ (A ∪ B) ∪ M := by
    intro w hw
    by_cases hA : G.Adj x w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hA⟩))
    by_cases hB : G.Adj y w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hB⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hw, hA, hB⟩)
  have hc₁ := (card_le_card hCover).trans (card_union_le (A ∪ B) M)
  have hc₂ := card_union_le A B
  change 5 ≤ A.card + B.card
  omega

open Classical in
/-- An eight-vertex untouched part at an eleven-vertex, nineteen-edge
residue separates a triangle and uses exactly sixteen edges. -/
theorem ten_anchor_eleven_residue_partition {I T : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hT : T ⊆ residue (G := G) I) (hEight : T.card = 8)
    (hIndT : ∀ V ⊆ T, G.IsIndepSet V → V.card ≤ 2) :
    let S := residue (G := G) I \ T
    S.card = 3 ∧ G.IsClique (S : Set (Fin 67)) ∧
      (∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) ∧ (G.induce (T : Set (Fin 67))).edgeFinset.card = 16 := by
  classical
  let R := residue (G := G) I
  let S := R \ T
  let J := G.induce (T : Set (Fin 67))
  let f : J ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hInd (V : Finset T) (hV : J.IsIndepSet V) : V.card ≤ 2 := by
    let W := V.map f.toEmbedding
    have hW : G.IsIndepSet W := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hV hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : W ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    simpa [W] using hIndT W hSub hW
  have hLower := eight_dense_of_independent_two J (by simpa using hEight) (hG.comap f.isContained) hInd
  have hPartition := residue_induced_edge_partition (G := G) hT
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = J.edgeFinset.card +
    (G.induce (S : Set (Fin 67))).edgeFinset.card + ∑ x ∈ S, (T.filter (G.Adj x)).card at hPartition
  rw [hEdges] at hPartition
  have hS : S.card = 3 := by simp [S, R, card_sdiff_of_subset hT, hR, hEight]
  have hClique : G.IsClique (S : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMissing
    have hc := nonadjacent_pair_crosses_eight hG
      (fun _ hv hvInd => ten_anchor_residue_independent_bound hNo14 hI hSize hv hvInd) hT hEight hx hy hne hMissing
    have hPair : (∑ v ∈ ({x, y} : Finset (Fin 67)), (T.filter (G.Adj v)).card) ≤
        ∑ v ∈ S, (T.filter (G.Adj v)).card :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hx (singleton_subset_iff.mpr hy)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hne] at hPair
    omega
  have hTriangleEdges : (G.induce (S : Set (Fin 67))).edgeFinset.card = 3 := by
    have h := residue_internal_degree_sum G S
    have hDegree (x : Fin 67) (hx : x ∈ S) : (S.filter (G.Adj x)).card = 2 := by
      have hSet : S.filter (G.Adj x) = S.erase x := by
        ext y
        exact ⟨fun hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩,
          fun hy => mem_filter.mpr ⟨(mem_erase.mp hy).2, hClique hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩⟩
      rw [hSet, card_erase_of_mem hx, hS]
    rw [sum_congr rfl hDegree, sum_const, smul_eq_mul, hS] at h
    omega
  have hZero : (∑ x ∈ S, (T.filter (G.Adj x)).card) = 0 := by omega
  refine ⟨hS, hClique, ?_, by change J.edgeFinset.card = 16; omega⟩
  intro x hx y hy hxy
  have hPos : 0 < (T.filter (G.Adj x)).card := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  have hTotal := single_le_sum (fun v _ => Nat.zero_le ((T.filter (G.Adj v)).card)) hx
  change (T.filter (G.Adj x)).card ≤ (∑ v ∈ S, (T.filter (G.Adj v)).card) at hTotal
  omega

end Erdos151.Order67
