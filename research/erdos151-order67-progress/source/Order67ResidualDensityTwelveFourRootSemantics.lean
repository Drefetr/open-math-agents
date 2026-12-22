import Order67ResidualRootCut
import Order67ResidualRootBudget
import Order67ResidualDensityTwelveFourPhysicalLemmas
import Order67HighMaskCode

/-! Semantic foundations for graph-to-root-cut projection. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A Boolean count over a numeric range is the cardinality of the same
predicate on the corresponding finite type. -/
theorem residual_range_filter_card (d : Nat) (p : Nat → Bool) :
    ((List.range d).filter p).length = (univ.filter (fun i : Fin d => p i.val)).card := by
  let L := (List.range d).filter p
  have hnodup : L.Nodup := List.Nodup.filter p List.nodup_range
  have hset : L.toFinset = (univ.filter (fun i : Fin d => p i.val)).image Fin.val := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, mem_image, mem_filter,
      mem_univ, true_and]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x,hx⟩, hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
  have hc := List.toFinset_card_of_nodup hnodup
  rw [hset, card_image_of_injective _ Fin.val_injective] at hc
  exact hc.symm

theorem residual_range_sum (d : Nat) (f : Nat → Nat) :
    ((List.range d).map f).sum = ∑ i : Fin d, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem residual_root_mask_code_card {s : Nat} (M : Finset (Fin s)) :
    residualRootMaskCard s (rootMaskCode M) = M.card := by
  rw [residualRootMaskCard, residual_range_filter_card]
  congr 1
  ext i
  simp [rootMaskCode_testBit]

open Classical in
/-- The numerical row-degree count agrees with the decoded graph degree. -/
theorem residual_root_neighbor_degree_count {d : Nat} (rows : Array Nat) (i : Fin d) :
    residualRootNeighborDegree d rows i.val = (atlasGraphOfRows rows).degree i := by
  rw [residualRootNeighborDegree, residual_range_filter_card,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp [residualRootAdj_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residual_root_mask_card_seven_check :
    ∀ m : Fin 128, residualRootMaskCard 7 m.val = (maskFinset m.val : Finset (Fin 7)).card := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem residual_root_mask_card_eight_check :
    ∀ m : Fin 256, residualRootMaskCard 8 m.val = (maskFinset m.val : Finset (Fin 8)).card := by
  decide +kernel

theorem residual_root_mask_code_card_seven (M : Finset (Fin 7)) :
    residualRootMaskCard 7 (rootMaskCode M) = M.card := by
  have hbound : rootMaskCode M < 128 := by simpa using rootMaskCode_bound M
  simpa using residual_root_mask_card_seven_check ⟨rootMaskCode M, hbound⟩

theorem residual_root_mask_code_card_eight (M : Finset (Fin 8)) :
    residualRootMaskCard 8 (rootMaskCode M) = M.card := by
  have hbound : rootMaskCode M < 256 := by simpa using rootMaskCode_bound M
  simpa using residual_root_mask_card_eight_check ⟨rootMaskCode M, hbound⟩

theorem residual_root_pairs_membership (n a b : Nat) :
    (a,b) ∈ residualRootPairs n ↔ a < n ∧ b < n ∧ a < b := by
  simp [residualRootPairs, List.mem_flatMap, List.mem_filterMap]

theorem residual_root_triples_membership (n a b c : Nat) :
    (a,b,c) ∈ residualRootTriples n ↔ a < n ∧ b < n ∧ c < n ∧ a < b ∧ b < c := by
  simp [residualRootTriples, List.mem_flatMap, List.mem_filterMap,
    residual_root_pairs_membership, and_assoc, and_left_comm, and_comm]

theorem residual_root_outside_adj_iff {s : Nat} (rows : Array Nat) (i j : Fin s) :
    residualRootOutsideAdj rows i.val j.val = true ↔ (atlasGraphOfRows rows)ᶜ.Adj i j := by
  have h := residualRootAdj_iff rows i j
  cases hval : residualRootAdj rows i.val j.val <;>
    simp [residualRootOutsideAdj, hval, SimpleGraph.compl_adj, Fin.ext_iff] at * <;> tauto

theorem residual_root_outside_triangles_membership (s : Nat) (rows : Array Nat) (a b c : Nat) :
    (a,b,c) ∈ residualRootOutsideTriangles s rows ↔
      a < s ∧ b < s ∧ c < s ∧ a < b ∧ b < c ∧
      residualRootOutsideAdj rows a b = true ∧ residualRootOutsideAdj rows a c = true ∧
      residualRootOutsideAdj rows b c = true := by
  simp [residualRootOutsideTriangles, residual_root_triples_membership,
    and_assoc, and_left_comm, and_comm]

open Classical in
/-- A triangle-free selected set passes the search's row triangle test. -/
theorem residual_root_triangle_mask_check {s : Nat} (rows : Array Nat) (M : Finset (Fin s))
    (hfree : (atlasGraphOfRows rows)ᶜ.CliqueFreeOn (M : Set (Fin s)) 3) :
    (residualRootOutsideTriangles s rows).all (fun (a,b,c) =>
      !((rootMaskCode M).testBit a && (rootMaskCode M).testBit b &&
        (rootMaskCode M).testBit c)) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b,c⟩ ht
  obtain ⟨ha,hb,hc,hab,hbc,heab,heac,hebc⟩ :=
    (residual_root_outside_triangles_membership s rows a b c).mp ht
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  let C : Fin s := ⟨c,hc⟩
  have hbitA : (rootMaskCode M).testBit a = decide (A ∈ M) := rootMaskCode_testBit M A
  have hbitB : (rootMaskCode M).testBit b = decide (B ∈ M) := rootMaskCode_testBit M B
  have hbitC : (rootMaskCode M).testBit c = decide (C ∈ M) := rootMaskCode_testBit M C
  dsimp only
  rw [hbitA,hbitB,hbitC]
  by_cases hA : A ∈ M <;> by_cases hB : B ∈ M <;> by_cases hC : C ∈ M <;>
    simp [hA,hB,hC]
  exfalso
  have hab' : (atlasGraphOfRows rows)ᶜ.Adj A B := (residual_root_outside_adj_iff rows A B).mp heab
  have hac' : (atlasGraphOfRows rows)ᶜ.Adj A C := (residual_root_outside_adj_iff rows A C).mp heac
  have hbc' : (atlasGraphOfRows rows)ᶜ.Adj B C := (residual_root_outside_adj_iff rows B C).mp hebc
  have ht' : (atlasGraphOfRows rows)ᶜ.IsNClique 3 ({A,B,C} : Finset (Fin s)) :=
    is3Clique_iff.mpr ⟨A,B,C,hab',hac',hbc',rfl⟩
  apply hfree ?_ ht'
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

open Classical in
/-- An independent common selection passes the adjacent-pair test. -/
theorem residual_root_intersection_mask_check {s : Nat} (rows : Array Nat)
    (M N : Finset (Fin s))
    (hind : (atlasGraphOfRows rows)ᶜ.IsIndepSet ((M ∩ N : Finset (Fin s)) : Set (Fin s))) :
    residualRootIntersectionCheck s rows (rootMaskCode M &&& rootMaskCode N) = true := by
  unfold residualRootIntersectionCheck
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hp
  obtain ⟨hp, hab⟩ := List.mem_filter.mp hp
  obtain ⟨ha,hb,hlt⟩ := (residual_root_pairs_membership s a b).mp hp
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  have hne : A ≠ B := by intro h; have he := congrArg Fin.val h; change a = b at he; omega
  have hadj : (atlasGraphOfRows rows)ᶜ.Adj A B := (residual_root_outside_adj_iff rows A B).mp hab
  dsimp only
  rw [Nat.testBit_and, Nat.testBit_and, rootMaskCode_testBit M A, rootMaskCode_testBit N A,
    rootMaskCode_testBit M B, rootMaskCode_testBit N B]
  by_cases hAM : A ∈ M <;> by_cases hAN : A ∈ N <;>
    by_cases hBM : B ∈ M <;> by_cases hBN : B ∈ N <;>
    simp [hAM,hAN,hBM,hBN]
  exact False.elim (hind (mem_inter.mpr ⟨hAM,hAN⟩) (mem_inter.mpr ⟨hBM,hBN⟩) hne hadj)

open Classical in
/-- A clique among common misses passes the nonadjacent-pair test. -/
theorem residual_root_union_mask_check {s : Nat} (rows : Array Nat)
    (M N : Finset (Fin s))
    (hclique : (atlasGraphOfRows rows)ᶜ.IsClique (((M ∪ N)ᶜ : Finset (Fin s)) : Set (Fin s))) :
    residualRootUnionCheck s rows (rootMaskCode M ||| rootMaskCode N) = true := by
  unfold residualRootUnionCheck
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hp
  obtain ⟨hp, hab⟩ := List.mem_filter.mp hp
  obtain ⟨ha,hb,hlt⟩ := (residual_root_pairs_membership s a b).mp hp
  let A : Fin s := ⟨a,ha⟩
  let B : Fin s := ⟨b,hb⟩
  have hne : A ≠ B := by intro h; have he := congrArg Fin.val h; change a = b at he; omega
  have hadj : (atlasGraphOfRows rows).Adj A B := (residualRootAdj_iff rows A B).mp hab
  dsimp only
  rw [Nat.testBit_or, Nat.testBit_or, rootMaskCode_testBit M A, rootMaskCode_testBit N A,
    rootMaskCode_testBit M B, rootMaskCode_testBit N B]
  by_cases hAM : A ∈ M <;> by_cases hAN : A ∈ N <;>
    by_cases hBM : B ∈ M <;> by_cases hBN : B ∈ N <;>
    simp [hAM,hAN,hBM,hBN]
  have hA : A ∈ (M ∪ N)ᶜ := by simp [hAM,hAN]
  have hB : B ∈ (M ∪ N)ᶜ := by simp [hBM,hBN]
  exact False.elim ((((atlasGraphOfRows rows).compl_adj _ _).mp (hclique hA hB hne)).2 hadj)

open Classical in
/-- Build a root-cut model from its selected vertex sets and the corresponding
graph-theoretic row, pair, degree, and total-crossing facts. -/
theorem residual_root_cut_model_of_sets {s d budget : Nat} (outside neighbors : Array Nat)
    (M : Nat → Finset (Fin s))
    (hcard : ∀ i < d, residualRootMaskCard s (rootMaskCode (M i)) = (M i).card)
    (hdegree : ∀ i < d, d - 1 - residualRootNeighborDegree d neighbors i ≤ (M i).card)
    (hrow : ∀ i < d, (atlasGraphOfRows outside)ᶜ.CliqueFreeOn ((M i : Finset (Fin s)) : Set (Fin s)) 3)
    (hadj : ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = true →
      (atlasGraphOfRows outside)ᶜ.IsIndepSet ((M i ∩ M j : Finset (Fin s)) : Set (Fin s)))
    (hnon : ∀ i j, i < d → j < d → i ≠ j → residualRootAdj neighbors i j = false →
      (atlasGraphOfRows outside)ᶜ.IsClique (((M i ∪ M j)ᶜ : Finset (Fin s)) : Set (Fin s)))
    (hbudget : ((List.range d).map fun i => (M i).card).sum ≤ budget) :
    ResidualRootCutModel s d outside neighbors budget (fun i => rootMaskCode (M i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact rootMaskCode_bound (M i)
  · intro i hi
    unfold residualRootRowCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [hcard i hi]; exact hdegree i hi,
      residual_root_triangle_mask_check outside (M i) (hrow i hi)⟩
  · intro i j hi hj hij
    unfold residualRootPairCheck
    cases h : residualRootAdj neighbors i j with
    | false =>
      simpa [h] using residual_root_union_mask_check outside (M i) (M j) (hnon i j hi hj hij h)
    | true =>
      simpa [h] using residual_root_intersection_mask_check outside (M i) (M j) (hadj i j hi hj hij h)
  · have heq : (List.range d).map (fun i => residualRootMaskCard s (rootMaskCode (M i))) =
        (List.range d).map (fun i => (M i).card) := by
      apply List.map_congr_left
      intro i hi
      exact hcard i (List.mem_range.mp hi)
    simpa [heq] using hbudget

end Erdos151.Order67
