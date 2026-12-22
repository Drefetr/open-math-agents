import Order67NineAnchorPhysicalBudget
import Order67ResidualRootDensityStronger
import Order67FourFiveRootWidthDensity

/-! Cross-contact lower bounds for a size-two private group in an order-19
nine-anchor residue. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem untouched_seventeen_edge_floor_local {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {T : Finset (Fin 67)} (hG : G.CliqueFree 4) (hT : T.card = 17)
    (hInd : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3) :
    68 ≤ (G.induce (T : Set (Fin 67))).edgeFinset.card := by
  have hDegree (x : Fin 67) (hx : x ∈ T) : 8 ≤ (T.filter (G.Adj x)).card := by
    let S := T.filter fun y => y ≠ x ∧ ¬ G.Adj x y
    have hSmall := card_le_eight_of_independent_two (T := S) hG (fun J hJ hJInd => by
      have hNew := hInd (insert x J) (insert_subset hx fun _ hy => (mem_filter.mp (hJ hy)).1)
        (indep_insert_of_misses hJInd fun _ hy => (mem_filter.mp (hJ hy)).2.2)
      have hOut : x ∉ J := fun ha => (mem_filter.mp (hJ ha)).2.1 rfl
      rw [card_insert_of_notMem hOut] at hNew
      omega)
    have hMiss : T.filter (fun y => ¬ G.Adj x y) = insert x S := by
      ext y
      by_cases hy : y = x
      · subst y
        simp [S, hx]
      · simp [S, hy]
    have hOut : x ∉ S := by simp [S]
    have hSplit := card_filter_add_card_filter_not (s := T) (G.Adj x)
    rw [hMiss, card_insert_of_notMem hOut, hT] at hSplit
    omega
  have hSum := sum_le_sum hDegree
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hT] at hSum
  omega

open Classical in
private theorem fifteen_subset_edge_floor {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) {Q : Finset (Fin 67)} (hQ : Q.card = 15)
    (hInd : ∀ J ⊆ Q, G.IsIndepSet J → J.card ≤ 3) :
    48 ≤ (G.induce (Q : Set (Fin 67))).edgeFinset.card := by
  let A := G.induce (Q : Set (Fin 67))
  let e : Fin 15 ≃ Q := (Fintype.equivFinOfCardEq (by simpa using hQ)).symm
  let f : Fin 15 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := A.comap e
  let iso : B ≃g A := Iso.comap e A
  have hCl : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hCo : Bᶜ.CliqueFree 4 := by
    intro U hU
    have hBI : B.IsIndepSet U := by simpa only [isClique_compl] using hU.1
    have hSub : U.map f ⊆ Q := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    have hGI : G.IsIndepSet (U.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      have hB : B.Adj u v := by
        change G.Adj ((e u).val) ((e v).val)
        exact hxy
      exact hBI hu hv (fun h => hne (congrArg f h)) hB
    have hc := hInd (U.map f) hSub hGI
    rw [card_map, hU.2] at hc
    omega
  have hFloor := residual_fifteen_edges_ge_48 hCl hCo
  exact hFloor.trans_eq iso.card_edgeFinset_eq

open Classical in
/-- With nineteen residue vertices and at most 67 residue edges, a size-two
private group must have at least three crossings: otherwise seventeen
vertices are untouched, whose induced graph already has at least 68 edges. -/
theorem nine_anchor_nineteen_two_private_cross_at_least_three
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 19)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 67)
    (hP : (privateGroup (G := G) I a).card = 2) :
    3 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let cross := crossContacts (G := G) I R a
  change R.card = 19 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 67 at hEdges
  change P.card = 2 at hP
  by_contra! hCross
  change cross < 3 at hCross
  have hSpend : R.card ≤ T.card + cross := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + cross at hSpend
  have hInd (J : Finset (Fin 67)) (hJT : J ⊆ T) (hJ : G.IsIndepSet J) : J.card ≤ 3 := by
    have hb := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJT hJ
    change P.card + J.card + I.card ≤ 14 at hb
    omega
  have hTtoR : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hTcard : T.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG hInd
  have hT17 : T.card = 17 := by omega
  have hTR := hTtoR
  let S := R \ T
  have hFloor := untouched_seventeen_edge_floor_local hG hT17 hInd
  have hPart := residue_induced_edge_partition (G := G) hTR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (T : Set (Fin 67))).edgeFinset.card +
      (G.induce (S : Set (Fin 67))).edgeFinset.card +
      ∑ x ∈ S, (T.filter (G.Adj x)).card at hPart
  omega

open Classical in
/-- A local degree-five condition on the nineteen-vertex residue, together
with the standard untouched-set packing bound, forces at least five crossings
from a size-two private group when the residue has at most 58 edges. -/
theorem nine_anchor_nineteen_two_private_cross_at_least_five
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 19)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 58)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hMin : ∀ x ∈ residue (G := G) I,
      5 ≤ ((residue (G := G) I).filter (G.Adj x)).card) :
    5 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let cross := crossContacts (G := G) I R a
  change R.card = 19 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 58 at hEdges
  change P.card = 2 at hP
  by_contra! hCross
  change cross < 5 at hCross
  have hSpend : R.card ≤ T.card + cross := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + cross at hSpend
  have hInd (J : Finset (Fin 67)) (hJT : J ⊆ T) (hJ : G.IsIndepSet J) : J.card ≤ 3 := by
    have hb := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJT hJ
    change P.card + J.card + I.card ≤ 14 at hb
    omega
  have hTtoR : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hTcard : T.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG hInd
  have hLarge : 15 ≤ T.card := by omega
  obtain ⟨Q, hQT, hQcard⟩ := exists_subset_card_eq hLarge
  have hQI (J : Finset (Fin 67)) (hJQ : J ⊆ Q) (hJ : G.IsIndepSet J) : J.card ≤ 3 :=
    hInd J (hJQ.trans hQT) hJ
  have hQfloor := fifteen_subset_edge_floor hG hQcard hQI
  have hQR : Q ⊆ R := hQT.trans hTtoR
  let S := R \ Q
  have hSCard : S.card = 4 := by
    have hs := card_sdiff_add_card_eq_card hQR
    change S.card + Q.card = R.card at hs
    omega
  have hSdeg (x : Fin 67) (hx : x ∈ S) :
      (S.filter (G.Adj x)).card ≤ 3 := by
    have hSub : S.filter (G.Adj x) ⊆ S.erase x := by
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hyne : y ≠ x := by
        intro heq
        subst y
        exact G.irrefl (mem_filter.mp hy).2
      exact mem_erase.mpr ⟨hyne, hyS⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem hx, hSCard] at hCard
    omega
  have hSumS : (∑ x ∈ S, (S.filter (G.Adj x)).card) ≤ 12 := by
    have h := sum_le_sum hSdeg
    rw [sum_const, nsmul_eq_mul, hSCard] at h
    omega
  have hPartition : ∀ x ∈ S,
      (R.filter (G.Adj x)).card = (Q.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    intro x hx
    have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
    have hFilter : R.filter (G.Adj x) = (Q.filter (G.Adj x)) ∪ (S.filter (G.Adj x)) := by
      ext y
      constructor
      · intro hy
        have hyRS : y ∈ Q ∪ S := by rw [hUnion]; exact (mem_filter.mp hy).1
        rcases mem_union.mp hyRS with hyQ | hyS
        · exact mem_union_left _ (mem_filter.mpr ⟨hyQ, (mem_filter.mp hy).2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hyS, (mem_filter.mp hy).2⟩)
      · intro hy
        rcases mem_union.mp hy with hyQ | hyS
        · exact mem_filter.mpr ⟨hUnion ▸ mem_union_left _ ((mem_filter.mp hyQ).1), (mem_filter.mp hyQ).2⟩
        · exact mem_filter.mpr ⟨hUnion ▸ mem_union_right _ ((mem_filter.mp hyS).1), (mem_filter.mp hyS).2⟩
    have hDis : Disjoint (Q.filter (G.Adj x)) (S.filter (G.Adj x)) :=
      disjoint_left.mpr (by
        intro y hyQ hyS
        exact (mem_sdiff.mp (mem_filter.mp hyS).1).2 (mem_filter.mp hyQ).1)
    rw [hFilter, card_union_of_disjoint hDis]
  have hSdegLower : 20 ≤ ∑ x ∈ S, (R.filter (G.Adj x)).card := by
    calc
      20 = ∑ _x ∈ S, 5 := by simp [hSCard]
      _ ≤ ∑ x ∈ S, (R.filter (G.Adj x)).card := sum_le_sum (fun x hx => hMin x ((mem_sdiff.mp hx).1))
  have hCrossSum : 8 ≤ ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
    have hSplit :
        (∑ x ∈ S, (R.filter (G.Adj x)).card) =
          (∑ x ∈ S, (Q.filter (G.Adj x)).card) +
            (∑ x ∈ S, (S.filter (G.Adj x)).card) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x hx => hPartition x hx)
    rw [hSplit] at hSdegLower
    omega
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (Q : Set (Fin 67))).edgeFinset.card +
      (G.induce (S : Set (Fin 67))).edgeFinset.card +
      ∑ x ∈ S, (Q.filter (G.Adj x)).card at hPart
  have hAllEdge : 62 ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card := by
    have hInternalS := residue_internal_degree_sum G S
    have hESEdge : 2 * (G.induce (S : Set (Fin 67))).edgeFinset.card =
        ∑ x ∈ S, (S.filter (G.Adj x)).card := by
      simpa [two_mul, Nat.mul_comm] using hInternalS.symm
    have hSedgeLe : 2 * (G.induce (S : Set (Fin 67))).edgeFinset.card ≤ 12 := by
      rw [hESEdge]
      exact hSumS
    have hOutside : 14 ≤ (G.induce (S : Set (Fin 67))).edgeFinset.card +
        ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
      have hSplit :
          (∑ x ∈ S, (R.filter (G.Adj x)).card) =
            (∑ x ∈ S, (Q.filter (G.Adj x)).card) +
              (∑ x ∈ S, (S.filter (G.Adj x)).card) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun x hx => hPartition x hx)
      rw [hESEdge] at hSedgeLe
      rw [hSplit] at hSdegLower
      omega
    rw [hPart]
    omega
  omega

end Erdos151.Order67
