import Order67FourFiveTwentyFourTight104
import Order67FourFiveFourOutsideCut

/-! The capped order-24 graph has no degree-six vertex. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem independent_card_le_four_of_complement_clique_free {G : SimpleGraph (Fin 24)}
    (hGc : Gᶜ.CliqueFree 5) {S : Finset (Fin 24)} (hS : G.IsIndepSet S) : S.card ≤ 4 := by
  by_contra h
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
  have hTI : G.IsIndepSet T := by
    intro x hx y hy hne hxy
    exact hS (hTS hx) (hTS hy) hne hxy
  exact hGc T ⟨by simpa only [isClique_compl] using hTI, hT⟩

open Classical in
theorem twentyfour_no_degree_six_at_104 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 104) (hMin : ∀ x, 6 ≤ G.degree x)
    {v : Fin 24} (hv : G.degree v = 6) : False := by
  obtain ⟨eN, w, hN, hFar, hFarDegree, hLink, hAdj, hDegrees, hLow, hUpper, _⟩ :=
    twentyfour_d6_root_profile_at_104 hG hGc hEdges hMin v hv
  have hSide : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  let eS₀ : Fin 17 ≃ Gᶜ.neighborFinset v :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSide)).symm
  let eS : Fin 17 ↪ Fin 24 := eS₀.toEmbedding.trans (Function.Embedding.subtype _)
  have hS : univ.map eS = Gᶜ.neighborFinset v := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, rfl⟩ := mem_map.mp hz
      exact (eS₀ i).property
    · intro hz
      obtain ⟨i, hi⟩ := eS₀.surjective ⟨z, hz⟩
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have hSel (j : Fin 6) : w j =
      (residualRootLabeledSelection G eS eN j.val).card := by
    have hSplit := residual_root_labeled_degree_split v #[0, 0, 8, 4, 32, 16]
      eS eN hS hN hAdj j
    rw [hDegrees j] at hSplit
    omega
  have hsum : (∑ j : Fin 6, w j) = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  have h2 : 4 ≤ w 2 := by have h := hLow 2; norm_num at h; omega
  have h3 : 4 ≤ w 3 := by have h := hLow 3; norm_num at h; omega
  have h4 : 4 ≤ w 4 := by have h := hLow 4; norm_num at h; omega
  have h5 : 4 ≤ w 5 := by have h := hLow 5; norm_num at h; omega
  have hIsoSum : w 0 + w 1 ≤ 12 := by rw [hsum] at hUpper; omega
  let A0 := residualRootLabeledSelection G eS eN 0
  let A1 := residualRootLabeledSelection G eS eN 1
  let A2 := residualRootLabeledSelection G eS eN 2
  let A3 := residualRootLabeledSelection G eS eN 3
  let A4 := residualRootLabeledSelection G eS eN 4
  let A5 := residualRootLabeledSelection G eS eN 5
  have hA0 : A0.card = w 0 := by simpa [A0] using (hSel 0).symm
  have hA1 : A1.card = w 1 := by simpa [A1] using (hSel 1).symm
  let Z := univ \ (A0 ∪ A1)
  have hZ : 5 ≤ Z.card := by
    have hCard : Z.card = 17 - (A0 ∪ A1).card := by
      dsimp [Z]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hUnion : (A0 ∪ A1).card ≤ 12 := by
      have h := card_union_le A0 A1
      rw [hA0, hA1] at h
      omega
    rw [hCard]
    omega
  have hAlpha {S : Finset (Fin 24)} (hS : G.IsIndepSet S) : S.card ≤ 4 :=
    independent_card_le_four_of_complement_clique_free hGc hS
  have hApart : G.IsIndepSet ({eN 0, eN 1} : Finset (Fin 24)) := by
    apply independent_pair_of_not_adj
    intro h01
    have h := (hAdj 0 1).mp h01
    norm_num [atlasGraphOfRows] at h
  have h01ne : eN (0 : Fin 6) ≠ eN 1 := by
    intro h
    have := eN.injective h
    norm_num at this
  have hSideDis (i : Fin 6) (z : Fin 17) : eN i ≠ eS z := by
    intro he
    have hiN : eN i ∈ G.neighborFinset v := by
      rw [← hN]
      exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have hzS : eS z ∈ Gᶜ.neighborFinset v := by
      rw [← hS]
      exact mem_map.mpr ⟨z, mem_univ _, rfl⟩
    have hadj := (G.mem_neighborFinset v _).mp hiN
    have hnot := ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset v _).mp hzS)).2
    exact hnot (he ▸ hadj)
  have hCoverWitness (z : Fin 17) (hz0 : z ∉ A0) (hz1 : z ∉ A1)
      (hNoBoth23 : ¬ (G.Adj (eN 2) (eS z) ∧ G.Adj (eN 3) (eS z)))
      (hNoBoth45 : ¬ (G.Adj (eN 4) (eS z) ∧ G.Adj (eN 5) (eS z))) : False := by
    let j : Fin 6 := if G.Adj (eN 2) (eS z) then 3 else 2
    let k : Fin 6 := if G.Adj (eN 4) (eS z) then 5 else 4
    have hj : j = 2 ∨ j = 3 := by by_cases h : G.Adj (eN 2) (eS z) <;> simp [j, h]
    have hk : k = 4 ∨ k = 5 := by by_cases h : G.Adj (eN 4) (eS z) <;> simp [k, h]
    have hjmiss : ¬ G.Adj (eN j) (eS z) := by
      by_cases h : G.Adj (eN 2) (eS z)
      · have h3 : ¬ G.Adj (eN 3) (eS z) := fun h3 => hNoBoth23 ⟨h, h3⟩
        simpa [j, h] using h3
      · simpa [j, h] using h
    have hkmiss : ¬ G.Adj (eN k) (eS z) := by
      by_cases h : G.Adj (eN 4) (eS z)
      · have h5 : ¬ G.Adj (eN 5) (eS z) := fun h5 => hNoBoth45 ⟨h, h5⟩
        simpa [k, h] using h5
      · simpa [k, h] using h
    let J : Finset (Fin 6) := {0, 1, j, k}
    have hJI : (atlasGraphOfRows (n := 6) #[0, 0, 8, 4, 32, 16]).IsIndepSet J := by
      simp only [J]
      rcases hj with hj | hj <;> rw [hj] <;> rcases hk with hk | hk <;> rw [hk] <;> decide
    have hJcard : J.card = 4 := by
      simp only [J]
      rcases hj with hj | hj <;> rw [hj] <;> rcases hk with hk | hk <;> rw [hk] <;> decide
    have hmissJ : ∀ i ∈ J, ¬ G.Adj (eN i) (eS z) := by
      intro i hi
      simp [J] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact fun h => hz0 (by simpa [A0, residualRootLabeledSelection] using h)
      · exact fun h => hz1 (by simpa [A1, residualRootLabeledSelection] using h)
      · exact hjmiss
      · exact hkmiss
    have hJInd : G.IsIndepSet (J.map eN) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hy
      have hil : i ≠ l := by
        intro h
        exact hne (congrArg eN h)
      exact hJI hi hl hil ((hAdj i l).mp hxy)
    have hZext : eS z ∉ J.map eN := by
      intro hz
      obtain ⟨i, hi, heq⟩ := mem_map.mp hz
      exact hSideDis i z heq
    have h5 : G.IsIndepSet (↑(insert (eS z) (J.map eN) : Finset (Fin 24)) : Set (Fin 24)) := by
      intro x hx y hy hne hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact hne rfl
        · obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
          exact hmissJ i hi hxy.symm
      · rcases hy with rfl | hy
        · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
          exact (hmissJ i hi hxy).elim
        · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
          obtain ⟨l, hl, rfl⟩ := mem_map.mp hy
          have hil : i ≠ l := by
            intro h
            exact hne (congrArg eN h)
          exact hJI hi hl hil ((hAdj i l).mp hxy)
    have hAlpha := hAlpha h5
    have hCardB : (J.map eN).card = 4 := by rw [card_map, hJcard]
    have hCard5 : (insert (eS z) (J.map eN)).card = 5 := by
      rw [card_insert_of_notMem hZext, hCardB]
    omega
  have hCommonBound (a b : Fin 6) (hab : G.Adj (eN a) (eN b))
      (C : Finset (Fin 17)) (hC : ∀ z ∈ C,
        G.Adj (eN a) (eS z) ∧ G.Adj (eN b) (eS z))
      (hMiss : ∀ z ∈ C, z ∈ Z) : C.card ≤ 2 := by
    have hCInd : G.IsIndepSet (C.map eS) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      have hAi := (hC i hi).1
      have hBi := (hC i hi).2
      have hAj := (hC j hj).1
      have hBj := (hC j hj).2
      have hNoTri := residual_neighbor_triple_triangle_free hG hab hAi hAj
      exact hNoTri ⟨hBi, hBj, hxy⟩
    have hDis : Disjoint ({eN 0, eN 1} : Finset (Fin 24)) (C.map eS) := by
      apply Finset.disjoint_left.mpr
      intro x hxA hxC
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hxC
      simp only [mem_insert, mem_singleton] at hxA
      rcases hxA with hEq | hEq
      · exact hSideDis 0 z hEq.symm
      · exact hSideDis 1 z hEq.symm
    have hJoin : G.IsIndepSet (↑(({eN 0, eN 1} ∪ C.map eS) : Finset (Fin 24)) : Set (Fin 24)) := by
      intro x hx y hy hne hxy
      simp only [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hxA | hxC <;> rcases hy with hyA | hyC
      · exact hApart hxA hyA hne hxy
      · obtain ⟨z, hz, rfl⟩ := mem_map.mp hyC
        have hzZ := hMiss z hz
        have hznot := (mem_sdiff.mp hzZ).2
        simp only [mem_union] at hznot
        simp only [mem_insert, mem_singleton] at hxA
        rcases hxA with rfl | rfl
        · have hmem : z ∈ A0 := by simpa [A0, residualRootLabeledSelection] using hxy
          exact hznot (Or.inl hmem)
        · have hmem : z ∈ A1 := by simpa [A1, residualRootLabeledSelection] using hxy
          exact hznot (Or.inr hmem)
      · obtain ⟨z, hz, rfl⟩ := mem_map.mp hxC
        have hzZ := hMiss z hz
        have hznot := (mem_sdiff.mp hzZ).2
        simp only [mem_union] at hznot
        simp only [mem_insert, mem_singleton] at hyA
        rcases hyA with rfl | rfl
        · have hmem : z ∈ A0 := by simpa [A0, residualRootLabeledSelection] using hxy.symm
          exact hznot (Or.inl hmem)
        · have hmem : z ∈ A1 := by simpa [A1, residualRootLabeledSelection] using hxy.symm
          exact hznot (Or.inr hmem)
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hxC
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hyC
        have hx' : eS i ∈ C.map eS := mem_map.mpr ⟨i, hi, rfl⟩
        have hy' : eS j ∈ C.map eS := mem_map.mpr ⟨j, hj, rfl⟩
        exact hCInd hx' hy' hne hxy
    have hCard : ({eN 0, eN 1} ∪ C.map eS).card = 2 + C.card := by
      rw [card_union_of_disjoint hDis, show ({eN 0, eN 1} : Finset (Fin 24)).card = 2 by simp [h01ne],
        card_map]
    have hBound := hAlpha hJoin
    omega
  let C23 := Z ∩ (A2 ∩ A3)
  let C45 := Z ∩ (A4 ∩ A5)
  have h23 : C23.card ≤ 2 := by
    apply hCommonBound 2 3 ((hAdj 2 3).2 (by decide)) C23
    · intro z hz
      constructor
      · simpa [A2, residualRootLabeledSelection] using (mem_inter.mp (mem_inter.mp hz).2).1
      · simpa [A3, residualRootLabeledSelection] using (mem_inter.mp (mem_inter.mp hz).2).2
    · intro z hz
      exact (mem_inter.mp hz).1
  have h45 : C45.card ≤ 2 := by
    apply hCommonBound 4 5 ((hAdj 4 5).2 (by decide)) C45
    · intro z hz
      constructor
      · simpa [A4, residualRootLabeledSelection] using (mem_inter.mp (mem_inter.mp hz).2).1
      · simpa [A5, residualRootLabeledSelection] using (mem_inter.mp (mem_inter.mp hz).2).2
    · intro z hz
      exact (mem_inter.mp hz).1
  have hA2 (z : Fin 17) : z ∈ A2 ↔ G.Adj (eN 2) (eS z) := by
    simp [A2, residualRootLabeledSelection]
  have hA3 (z : Fin 17) : z ∈ A3 ↔ G.Adj (eN 3) (eS z) := by
    simp [A3, residualRootLabeledSelection]
  have hA4 (z : Fin 17) : z ∈ A4 ↔ G.Adj (eN 4) (eS z) := by
    simp [A4, residualRootLabeledSelection]
  have hA5 (z : Fin 17) : z ∈ A5 ↔ G.Adj (eN 5) (eS z) := by
    simp [A5, residualRootLabeledSelection]
  have hCover : Z ⊆ C23 ∪ C45 := by
    intro z hz
    by_contra hn
    have hz0 : z ∉ A0 := by
      intro hh
      exact (mem_sdiff.mp hz).2 (mem_union.mpr (Or.inl hh))
    have hz1 : z ∉ A1 := by
      intro hh
      exact (mem_sdiff.mp hz).2 (mem_union.mpr (Or.inr hh))
    have hn' : ¬ (z ∈ C23 ∨ z ∈ C45) := by simpa only [mem_union] using hn
    have hn23 : z ∉ A2 ∩ A3 := by
      intro hh
      have hmem : z ∈ C23 := Finset.mem_inter.mpr ⟨hz, hh⟩
      exact hn' (Or.inl hmem)
    have hn45 : z ∉ A4 ∩ A5 := by
      intro hh
      have hmem : z ∈ C45 := Finset.mem_inter.mpr ⟨hz, hh⟩
      exact hn' (Or.inr hmem)
    have hNoBoth23 : ¬ (G.Adj (eN 2) (eS z) ∧ G.Adj (eN 3) (eS z)) := by
      intro hh
      exact hn23 (Finset.mem_inter.mpr ⟨(hA2 z).2 hh.1, (hA3 z).2 hh.2⟩)
    have hNoBoth45 : ¬ (G.Adj (eN 4) (eS z) ∧ G.Adj (eN 5) (eS z)) := by
      intro hh
      exact hn45 (Finset.mem_inter.mpr ⟨(hA4 z).2 hh.1, (hA5 z).2 hh.2⟩)
    exact hCoverWitness z hz0 hz1 hNoBoth23 hNoBoth45
  have hCardCover : Z.card ≤ C23.card + C45.card := by
    calc
      Z.card ≤ (C23 ∪ C45).card := card_le_card hCover
      _ ≤ C23.card + C45.card := card_union_le _ _
  omega

end Erdos151.Order67
