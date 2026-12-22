import Order67NineAnchorLargeDensity

/-! A size-two group has an additional crossing edge in a sparse middle residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem untouched_seventeen_edge_floor {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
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
        simpa [S] using hx
      · simp [S, hy]
    have hOut : x ∉ S := by simp [S]
    have hSplit := card_filter_add_card_filter_not (s := T) (G.Adj x)
    rw [hMiss, card_insert_of_notMem hOut, hT] at hSplit
    omega
  have hSum := sum_le_sum hDegree
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hT] at hSum
  omega

def nineAnchorSparseEdgeLimit : Nat → Nat
  | 19 => 57
  | 20 => 65
  | 21 => 73
  | _ => 0

open Classical in
theorem nine_anchor_sparse_size_two_cross {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hLow : 19 ≤ (residue (G := G) I).card) (hHigh : (residue (G := G) I).card ≤ 21)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤
      nineAnchorSparseEdgeLimit (residue (G := G) I).card)
    (hp : (privateGroup (G := G) I a).card = 2) :
    (residue (G := G) I).card - 16 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let S := R \ T
  let z := R.card
  change 19 ≤ z at hLow
  change z ≤ 21 at hHigh
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ nineAnchorSparseEdgeLimit z at hEdges
  change z - 16 ≤ crossContacts (G := G) I R a
  by_contra! hSmall
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change z ≤ T.card + crossContacts (G := G) I R a at hSpend
  have hInd (J : Finset (Fin 67)) (hJT : J ⊆ T) (hJ : G.IsIndepSet J) : J.card ≤ 3 := by
    have hb := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJT hJ
    omega
  have hT := clique_free_independence_three_card_le_seventeen hG hInd
  have hOrder : T.card = 17 := by omega
  have hTEdges := untouched_seventeen_edge_floor hG hOrder hInd
  have hTR : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hPart := residue_induced_edge_partition (G := G) hTR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (T : Set (Fin 67))).edgeFinset.card + (G.induce (S : Set (Fin 67))).edgeFinset.card +
      ∑ x ∈ S, (T.filter (G.Adj x)).card at hPart
  have hz : z = 21 := by
    interval_cases z <;> norm_num [nineAnchorSparseEdgeLimit] at hEdges ⊢ <;> omega
  have hCard : S.card = 4 := by
    have h := card_sdiff_add_card_eq_card hTR
    change S.card + T.card = z at h
    omega
  have hSEdges := complement_induced_edges_total G S
  rw [hCard] at hSEdges
  have hJoin : T ∪ S = R := union_sdiff_of_subset hTR
  have hDis : Disjoint T S := disjoint_left.mpr fun _ hT hS => (mem_sdiff.mp hS).2 hT
  have hDeg (x : Fin 67) (hx : x ∈ S) : 3 ≤ (T.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    have hR := nine_anchor_residue_internal_degree hG hNo14 hI hSize (mem_sdiff.mp hx).1
    change z ≤ (R.filter (G.Adj x)).card + 18 at hR
    rw [← hJoin, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at hR
    omega
  have hSum := sum_le_sum hDeg
  rw [sum_const, smul_eq_mul, hCard, sum_add_distrib, residue_internal_degree_sum] at hSum
  norm_num [nineAnchorSparseEdgeLimit, hz] at hEdges hSEdges hSum
  omega

end Erdos151.Order67
