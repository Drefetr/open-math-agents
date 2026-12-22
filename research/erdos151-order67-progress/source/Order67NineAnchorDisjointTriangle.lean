import Order67FourFourSeventeenRegular
import Order67FourFiveOutsideCut
import Order67NineAnchorForcedEdges

/-! The tight twenty-vertex cut has no ordinary unique vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem independent_triple_of_nine_le {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {T : Finset (Fin n)} (hT : 9 ≤ T.card) :
    ∃ J ⊆ T, J.card = 3 ∧ G.IsIndepSet J := by
  by_contra! h
  have hCap := card_le_eight_of_independent_two hG (T := T) (by
    intro J hJT hI
    by_contra! hLarge
    obtain ⟨K, hK, hCard⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
    exact h K (hK.trans hJT) hCard (hI.mono (coe_subset.mpr hK)))
  omega

open Classical in
theorem nine_anchor_disjoint_triangle_unique_sum_zero {G : SimpleGraph (Fin 67)}
    {I T U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hR : T ∪ U = residue (G := G) I) (hDis : Disjoint T U)
    (hT : T.card = 17) (hInd : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3)
    (hU : G.IsNClique 3 U) (hNoCross : ∀ x ∈ T, ∀ y ∈ U, ¬ G.Adj x y) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) = 0 := by
  let R := residue (G := G) I
  have hTR : T ⊆ R := by
    change T ⊆ residue (G := G) I
    rw [← hR]
    exact subset_union_left
  have hUR : U ⊆ R := by
    change U ⊆ residue (G := G) I
    rw [← hR]
    exact subset_union_right
  let e : Fin 17 ≃ T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hT)).symm
  let f : Fin 17 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hBT (i : Fin 17) : f i ∈ T := (e i).property
  have hBR (i : Fin 17) : f i ∈ R := hTR (hBT i)
  have hB : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hMapInd {J : Finset (Fin 17)} (hJ : B.IsIndepSet J) : G.IsIndepSet (J.map f) := by
    intro x hx y hy hne hAdj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hJ hi hj (fun h => hne (congrArg f h)) hAdj
  have hBc : Bᶜ.CliqueFree 4 := by
    intro J hJ
    have hIndependent : B.IsIndepSet J := by simpa only [isClique_compl] using hJ.1
    have hSub : J.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hBT i
    have h := hInd _ hSub (hMapInd hIndependent)
    rw [card_map, hJ.2] at h
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by have h := hU.2; omega)
  have hForceT {i j : Fin 17} (hij : B.Adj i j) : NineAnchorForcedEdge G R (f i) (f j) := by
    have hCount := four_four_seventeen_adjacent_codegree_eq_three hB hBc hij
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((B.neighborFinset i).filter (B.Adj j)).card by omega)
    have hwI := (B.mem_neighborFinset _ _).mp (mem_filter.mp hw).1
    have hwJ := (mem_filter.mp hw).2
    let M := univ \ (B.neighborFinset i ∪ B.neighborFinset j)
    have hM : M.card = 4 := four_four_seventeen_adjacent_common_misses_card hB hBc hij
    obtain ⟨J, hJM, hCard, hJ⟩ := independent_pair_of_four_le hB (S := M) (by omega)
    have hMiss {v : Fin 17} (hv : v ∈ J) : ¬ B.Adj i v ∧ ¬ B.Adj j v := by
      have h := (mem_sdiff.mp (hJM hv)).2
      simpa only [mem_union, not_or, B.mem_neighborFinset] using h
    have haJ : a ∉ J.map f := by
      intro h
      obtain ⟨k, _, hk⟩ := mem_map.mp h
      exact Finset.disjoint_left.mp hDis (hk ▸ hBT k) ha
    have hIndependent : G.IsIndepSet (insert a (J.map f) : Finset (Fin 67)) := by
      rw [coe_insert]
      apply (hMapInd hJ).insert
      intro v hv _
      obtain ⟨k, _, rfl⟩ := mem_map.mp hv
      exact ⟨fun h => hNoCross _ (hBT k) a ha h.symm, hNoCross _ (hBT k) a ha⟩
    refine ⟨hij, ⟨f w, hBR w, hwI.symm, hwJ.symm⟩, insert a (J.map f), ?_, ?_, hIndependent, ?_⟩
    · apply insert_subset (hUR ha)
      intro x hx
      obtain ⟨k, _, rfl⟩ := mem_map.mp hx
      exact hBR k
    · rw [card_insert_of_notMem haJ, card_map, hCard]
    · intro v hv
      rcases mem_insert.mp hv with hvEq | hv
      · subst v
        exact ⟨hNoCross _ (hBT i) a ha, hNoCross _ (hBT j) a ha⟩
      · obtain ⟨k, hk, rfl⟩ := mem_map.mp hv
        exact hMiss hk
  obtain ⟨J, hJT, hJCard, hJI⟩ := independent_triple_of_nine_le hG (T := T) (by omega)
  have hForceU {x y w : Fin 67} (hx : x ∈ U) (hy : y ∈ U) (hw : w ∈ U)
      (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) : NineAnchorForcedEdge G R x y :=
    ⟨hU.1 hx hy hxy, ⟨w, hUR hw, hU.1 hw hx hwx, hU.1 hw hy hwy⟩,
      J, hJT.trans hTR, hJCard, hJI,
      fun j hj => ⟨fun h => hNoCross j (hJT hj) x hx h.symm, fun h => hNoCross j (hJT hj) y hy h.symm⟩⟩
  have hEmpty : nineAnchorUniqueCandidates G R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxR, hxCan⟩ := mem_filter.mp hx
    change x ∈ residue (G := G) I at hxR
    rw [← hR] at hxR
    rcases mem_union.mp hxR with hxT | hxU
    · let i := e.symm ⟨x, hxT⟩
      have hi : f i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxT⟩)
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (B.neighborFinset i).card by
        rw [B.card_neighborFinset_eq_degree, four_four_seventeen_degree_eq_eight hB hBc]
        decide)
      have hij := (B.mem_neighborFinset _ _).mp hj
      obtain ⟨k, hk⟩ := card_pos.mp (show 0 < ((B.neighborFinset i).filter (B.Adj j)).card by
        rw [four_four_seventeen_adjacent_codegree_eq_three hB hBc hij]
        decide)
      have hik := (B.mem_neighborFinset _ _).mp (mem_filter.mp hk).1
      have hjk := (mem_filter.mp hk).2
      rw [← hi] at hxCan
      exact hxCan (f j) (hBR j) (f k) (hBR k) (hForceT hij) (hForceT hik) hjk
    · obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (U.erase x).card by
        rw [card_erase_of_mem hxU, hU.2]
        decide)
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((U.erase x).erase y).card by
        rw [card_erase_of_mem hy, card_erase_of_mem hxU, hU.2]
        decide)
      have hyU := mem_of_mem_erase hy
      have hzU := mem_of_mem_erase (mem_of_mem_erase hz)
      have hyx := (mem_erase.mp hy).1
      have hzx := (mem_erase.mp (mem_of_mem_erase hz)).1
      have hzy := (mem_erase.mp hz).1
      exact hxCan y (hUR hyU) z (hUR hzU)
        (hForceU hxU hyU hzU hyx.symm hzx hzy) (hForceU hxU hzU hyU hzx.symm hyx hzy.symm)
        (hU.1 hyU hzU hzy.symm)
  have h := nine_anchor_ordinary_unique_sum_le_candidates hG hNo14 hI hSize
  change (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) ≤ (nineAnchorUniqueCandidates G R).card at h
  rw [hEmpty, card_empty] at h
  exact Nat.eq_zero_of_le_zero h

end Erdos151.Order67
