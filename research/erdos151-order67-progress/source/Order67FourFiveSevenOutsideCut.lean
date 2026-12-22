import Order67FourFiveFiveOutsideCut

/-! A seven-vertex cut against a seventeen-vertex dense side. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem four_five_seven_outside_cross_ge_25 {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {R Q : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hQR : Q ⊆ R) (hR : R.card = 24) (hQ : Q.card = 17)
    (hIndR : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, 7 ≤ (R.filter (G.Adj x)).card) :
    25 ≤ ∑ x ∈ R \ Q, (Q.filter (G.Adj x)).card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  have hS : S.card = 7 := by
    dsimp [S]
    rw [card_sdiff_of_subset hQR, hR, hQ]
  have hDis : Disjoint Q S := Finset.disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
  have hSplit (x : Fin n) : (R.filter (G.Adj x)).card = w x + (S.filter (G.Adj x)).card := by
    have hFilter : R.filter (G.Adj x) = Q.filter (G.Adj x) ∪ S.filter (G.Adj x) := by
      calc
        R.filter (G.Adj x) = (Q ∪ S).filter (G.Adj x) := by rw [hUnion]
        _ = Q.filter (G.Adj x) ∪ S.filter (G.Adj x) := by rw [filter_union]
    rw [hFilter, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hOne (x : Fin n) (hx : x ∈ S) : 1 ≤ w x := by
    have hInside : (S.filter (G.Adj x)).card ≤ 6 := by
      have hSub : S.filter (G.Adj x) ⊆ S.erase x := fun y hy =>
        mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
      have hCard := card_le_card hSub
      rw [card_erase_of_mem hx, hS] at hCard
      exact hCard
    have h := hMin x (sdiff_subset hx)
    rw [hSplit] at h
    omega
  have hWidth {U : Finset (Fin n)} (hUS : U ⊆ S) (hU : U.card = 2)
      (hUI : G.IsIndepSet U) :
      9 ≤ ∑ x ∈ U, w x := by
    have h := four_five_independent_cut_width hG hIndR (hUS.trans sdiff_subset) hQR
      (hDis.symm.mono_left hUS) hUI (by omega) (by omega)
    rw [hU, show fourFiveCommonMissCap 2 = 8 by rfl] at h
    simpa [hQ, w] using h
  have hWidth3 {U : Finset (Fin n)} (hUS : U ⊆ S) (hU : U.card = 3)
      (hUI : G.IsIndepSet U) :
      14 ≤ ∑ x ∈ U, w x := by
    have h := four_five_independent_cut_width hG hIndR (hUS.trans sdiff_subset) hQR
      (hDis.symm.mono_left hUS) hUI (by omega) (by omega)
    rw [hU, show fourFiveCommonMissCap 3 = 3 by rfl] at h
    simpa [hQ, w] using h
  have hRest (U : Finset (Fin n)) (hUS : U ⊆ S) :
      (S \ U).card ≤ ∑ x ∈ S \ U, w x := by
    calc
      (S \ U).card = ∑ _x ∈ S \ U, (1 : Nat) := by simp
      _ ≤ ∑ x ∈ S \ U, w x := sum_le_sum fun x hx => hOne x (sdiff_subset hx)
  obtain ⟨P, hPS, hP, hPI⟩ := independent_pair_of_four_le hG
    (S := S) (by rw [hS]; omega)
  have hT : (S \ P).card = 5 := by
    rw [card_sdiff_of_subset hPS, hS, hP]
  rcases five_cut_pairs_or_triple hG hT with
      ⟨P₁, hP₁T, P₂, hP₂T, hP₁, hP₂, hP₁P₂, hP₁I, hP₂I⟩ | ⟨J, hJT, hJ, hJI⟩
  · have hP₁S : P₁ ⊆ S := hP₁T.trans sdiff_subset
    have hP₂S : P₂ ⊆ S := hP₂T.trans sdiff_subset
    let U := P ∪ P₁ ∪ P₂
    have hUS : U ⊆ S := by
      dsimp [U]
      exact union_subset (union_subset hPS hP₁S) hP₂S
    have hDis₁ : Disjoint P P₁ := disjoint_left.mpr fun _ hp hp₁ => (mem_sdiff.mp (hP₁T hp₁)).2 hp
    have hDis₂ : Disjoint (P ∪ P₁) P₂ := by
      apply Finset.disjoint_left.mpr
      intro x hx hx₂
      simp only [mem_union] at hx
      rcases hx with hp | hp₁
      · exact (mem_sdiff.mp (hP₂T hx₂)).2 hp
      · exact disjoint_left.mp hP₁P₂ hp₁ hx₂
    have hCardU : U.card = 6 := by
      dsimp [U]
      rw [card_union_of_disjoint hDis₂, card_union_of_disjoint hDis₁, hP, hP₁, hP₂]
    have hCrossU : 27 ≤ ∑ x ∈ U, w x := by
      dsimp [U]
      rw [sum_union hDis₂, sum_union hDis₁]
      have hp := hWidth hPS hP hPI
      have hp₁ := hWidth hP₁S hP₁ hP₁I
      have hp₂ := hWidth hP₂S hP₂ hP₂I
      omega
    have hTotal : (∑ x ∈ S, w x) = (∑ x ∈ U, w x) + ∑ x ∈ S \ U, w x := by
      have hDisU : Disjoint U (S \ U) := Finset.disjoint_left.mpr fun _ hu hs =>
        (mem_sdiff.mp hs).2 hu
      calc
        (∑ x ∈ S, w x) = ∑ x ∈ U ∪ (S \ U), w x := by rw [union_sdiff_of_subset hUS]
        _ = (∑ x ∈ U, w x) + ∑ x ∈ S \ U, w x := sum_union hDisU
    have hLast : 1 ≤ (S \ U).card := by rw [card_sdiff_of_subset hUS, hS, hCardU]
    have hRest' : 1 ≤ ∑ x ∈ S \ U, w x := hLast.trans (hRest U hUS)
    rw [hTotal]
    omega
  · have hJS : J ⊆ S := hJT.trans sdiff_subset
    let U := P ∪ J
    have hUS : U ⊆ S := by dsimp [U]; exact union_subset hPS hJS
    have hDisPJ : Disjoint P J := disjoint_left.mpr fun _ hp hj =>
      (mem_sdiff.mp (hJT hj)).2 hp
    have hCardU : U.card = 5 := by
      dsimp [U]
      rw [card_union_of_disjoint hDisPJ, hP, hJ]
    have hCrossU : 23 ≤ ∑ x ∈ U, w x := by
      dsimp [U]
      rw [sum_union hDisPJ]
      have hp := hWidth hPS hP hPI
      have hj := hWidth3 hJS hJ hJI
      omega
    have hTotal : (∑ x ∈ S, w x) = (∑ x ∈ U, w x) + ∑ x ∈ S \ U, w x := by
      have hDisU : Disjoint U (S \ U) := Finset.disjoint_left.mpr fun _ hu hs =>
        (mem_sdiff.mp hs).2 hu
      calc
        (∑ x ∈ S, w x) = ∑ x ∈ U ∪ (S \ U), w x := by rw [union_sdiff_of_subset hUS]
        _ = (∑ x ∈ U, w x) + ∑ x ∈ S \ U, w x := sum_union hDisU
    have hLast : 2 ≤ (S \ U).card := by rw [card_sdiff_of_subset hUS, hS, hCardU]
    have hRest' : 2 ≤ ∑ x ∈ S \ U, w x := hLast.trans (hRest U hUS)
    rw [hTotal]
    omega

open Classical in
theorem four_five_seven_outside_edge_gain {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {R Q : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hQR : Q ⊆ R) (hR : R.card = 24) (hQ : Q.card = 17)
    (hIndR : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, 7 ≤ (R.filter (G.Adj x)).card)
    (hQEdge : 68 ≤ (G.induce (Q : Set (Fin n))).edgeFinset.card) :
    105 ≤ (G.induce (R : Set (Fin n))).edgeFinset.card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  let eS := (G.induce (S : Set (Fin n))).edgeFinset.card
  have hS : S.card = 7 := by
    dsimp [S]
    rw [card_sdiff_of_subset hQR, hR, hQ]
  have hDis : Disjoint Q S := Finset.disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
  have hSplit (x : Fin n) : (R.filter (G.Adj x)).card = w x + (S.filter (G.Adj x)).card := by
    have hFilter : R.filter (G.Adj x) = Q.filter (G.Adj x) ∪ S.filter (G.Adj x) := by
      calc
        R.filter (G.Adj x) = (Q ∪ S).filter (G.Adj x) := by rw [hUnion]
        _ = Q.filter (G.Adj x) ∪ S.filter (G.Adj x) := by rw [filter_union]
    rw [hFilter, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hDegree (x : Fin n) (hx : x ∈ S) : 7 ≤ w x + (S.filter (G.Adj x)).card := by
    rw [← hSplit]
    exact hMin x (sdiff_subset hx)
  have hSum := sum_le_sum hDegree
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  change 49 ≤ (∑ x ∈ S, w x) + 2 * eS at hSum
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + eS + ∑ x ∈ S, w x at hPart
  have hCross := four_five_seven_outside_cross_ge_25 hG hQR hR hQ hIndR hMin
  change 25 ≤ (∑ x ∈ S, w x) at hCross
  by_cases hSmall : eS ≤ 12
  · have hGain : 37 ≤ eS + ∑ x ∈ S, w x := by omega
    rw [hPart]
    omega
  · have hGain : 37 ≤ eS + ∑ x ∈ S, w x := by omega
    rw [hPart]
    omega

end Erdos151.Order67
