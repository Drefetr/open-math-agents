import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Degree balance for the all-`T` two-isolate configuration. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The two sides have total size eight and at least three vertices each.
The cross-cut has the same size from either side, and four marked leaves
use the remaining degree-three incidences. -/
theorem two_isolate_eight_t_balance_arithmetic {a b leavesA leavesB cut : Nat}
    (hTotal : a + b = 8) (_ha : 3 ≤ a) (_hb : 3 ≤ b)
    (hLeaves : leavesA + leavesB = 4)
    (hA : 3 * a = cut + leavesA) (hB : 3 * b = cut + leavesB) :
    a = 4 ∧ b = 4 ∧ leavesA = 2 ∧ leavesB = 2 := by
  omega

open Classical in
noncomputable def allTAdjacencyCut {n : Nat} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) : Nat :=
  ∑ x ∈ A, (B.filter (G.Adj x)).card

open Classical in
private theorem adjacencyCut_comm {n : Nat} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) : allTAdjacencyCut G A B = allTAdjacencyCut G B A := by
  unfold allTAdjacencyCut
  simp only [card_eq_sum_ones, sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  rw [G.adj_comm]

open Classical in
private theorem adjacencyCut_union_right {n : Nat} (G : SimpleGraph (Fin n))
    (A B C : Finset (Fin n)) (hBC : Disjoint B C) :
    allTAdjacencyCut G A (B ∪ C) = allTAdjacencyCut G A B + allTAdjacencyCut G A C := by
  unfold allTAdjacencyCut
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [filter_union, card_union_of_disjoint (hBC.mono (filter_subset _ _) (filter_subset _ _))]

open Classical in
private theorem adjacencyCut_independent {n : Nat} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (hA : G.IsIndepSet A) : allTAdjacencyCut G A A = 0 := by
  unfold allTAdjacencyCut
  apply sum_eq_zero
  intro x hx
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro y hy hxy
  exact hA hx hy hxy.ne hxy

open Classical in
/-- Graph projection of the all-`T` balance. `A,B` are the two endpoint
classes and `V` the four leaves. Internal edges in each class are absent;
every `T` has three high neighbors among `A ∪ B ∪ V`, and every leaf has
one `T` mate. The two isolated marks have no high contacts, so do not enter
these degree counts. -/
theorem two_isolate_eight_t_balance {n : Nat} (G : SimpleGraph (Fin n))
    (A B V : Finset (Fin n))
    (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (hSize : A.card + B.card = 8) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card)
    (hV : V.card = 4) (hAInd : G.IsIndepSet A) (hBInd : G.IsIndepSet B)
    (hTdegree : ∀ x ∈ A ∪ B, ((A ∪ B ∪ V).filter (G.Adj x)).card = 3)
    (hVdegree : ∀ x ∈ V, ((A ∪ B).filter (G.Adj x)).card = 1) :
    A.card = 4 ∧ B.card = 4 ∧ allTAdjacencyCut G A V = 2 ∧ allTAdjacencyCut G B V = 2 := by
  have hLeft : allTAdjacencyCut G A (A ∪ B ∪ V) = 3 * A.card := by
    unfold allTAdjacencyCut
    calc
      (∑ x ∈ A, ((A ∪ B ∪ V).filter (G.Adj x)).card) = ∑ _ ∈ A, (3 : Nat) := by
        apply sum_congr rfl
        intro x hx
        exact hTdegree x (mem_union_left _ hx)
      _ = 3 * A.card := by simp [Nat.mul_comm]
  have hRight : allTAdjacencyCut G B (A ∪ B ∪ V) = 3 * B.card := by
    unfold allTAdjacencyCut
    calc
      (∑ x ∈ B, ((A ∪ B ∪ V).filter (G.Adj x)).card) = ∑ _ ∈ B, (3 : Nat) := by
        apply sum_congr rfl
        intro x hx
        exact hTdegree x (mem_union_right _ hx)
      _ = 3 * B.card := by simp [Nat.mul_comm]
  have hAllV : allTAdjacencyCut G V (A ∪ B) = 4 := by
    unfold allTAdjacencyCut
    calc
      (∑ x ∈ V, ((A ∪ B).filter (G.Adj x)).card) = ∑ _ ∈ V, (1 : Nat) := by
        apply sum_congr rfl
        exact hVdegree
      _ = 4 := by simp [hV]
  have hABV : Disjoint (A ∪ B) V := Finset.disjoint_union_left.mpr ⟨hAV, hBV⟩
  rw [adjacencyCut_union_right G A (A ∪ B) V hABV,
    adjacencyCut_union_right G A A B hAB, adjacencyCut_independent G A hAInd] at hLeft
  rw [adjacencyCut_union_right G B (A ∪ B) V hABV,
    adjacencyCut_union_right G B A B hAB, adjacencyCut_independent G B hBInd] at hRight
  rw [adjacencyCut_union_right G V A B hAB,
    adjacencyCut_comm G V A, adjacencyCut_comm G V B] at hAllV
  have hCut := adjacencyCut_comm G A B
  apply two_isolate_eight_t_balance_arithmetic (a := A.card) (b := B.card)
    (leavesA := allTAdjacencyCut G A V) (leavesB := allTAdjacencyCut G B V)
    (cut := allTAdjacencyCut G A B) hSize hA3 hB3
  · omega
  · omega
  · omega

open Classical in
/-- An independent row meeting at least three of four leaves cannot choose
a high adjacent to two distinct leaves. -/
theorem four_leaf_row_excludes_double_mate {n : Nat} (G : SimpleGraph (Fin n))
    (V row : Finset (Fin n)) (x u v : Fin n)
    (hV : V.card = 4) (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hIndependent : G.IsIndepSet row) (hThree : 3 ≤ (V ∩ row).card)
    (hxu : G.Adj x u) (hxv : G.Adj x v) : x ∉ row := by
  intro hx
  have huNot : u ∉ row := fun h => hIndependent hx h hxu.ne hxu
  have hvNot : v ∉ row := fun h => hIndependent hx h hxv.ne hxv
  have hSub : V ∩ row ⊆ V \ {u, v} := by
    intro y hy
    obtain ⟨hyV, hyRow⟩ := mem_inter.mp hy
    apply mem_sdiff.mpr
    refine ⟨hyV, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact huNot hyRow
    · exact hvNot hyRow
  have hPair : ({u, v} : Finset (Fin n)) ⊆ V := by
    simp [insert_subset_iff, hu, hv]
  have hPairCard : ({u, v} : Finset (Fin n)).card = 2 := by simp [huv]
  have hSplit := card_sdiff_add_card_eq_card hPair
  have hBound := card_le_card hSub
  omega

open Classical in
/-- A class whose total leaf incidence is two gives each of its vertices
at most two leaf neighbors. Applied to both classes, this supplies
`hLeafCap` in `all_t_four_leaves_distinct_mates`. -/
theorem balanced_classes_leaf_cap {n : Nat} (G : SimpleGraph (Fin n))
    (A B V : Finset (Fin n))
    (hA : allTAdjacencyCut G A V = 2) (hB : allTAdjacencyCut G B V = 2) :
    ∀ x ∈ A ∪ B, (V.filter (G.Adj x)).card ≤ 2 := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · have h := single_le_sum (fun y hy => Nat.zero_le ((V.filter (G.Adj y)).card)) hx
    change (V.filter (G.Adj x)).card ≤ allTAdjacencyCut G A V at h
    omega
  · have h := single_le_sum (fun y hy => Nat.zero_le ((V.filter (G.Adj y)).card)) hx
    change (V.filter (G.Adj x)).card ≤ allTAdjacencyCut G B V at h
    omega

open Classical in
/-- If every `T` row is independent, selects at least three of four leaves,
and retains all old high neighbors, then a degree-three `T` with at most
two leaf neighbors cannot be the common mate of two leaves. The leaf cap is
supplied in each class by the two-incidence balance theorem above. -/
theorem all_t_four_leaves_distinct_mates {n : Nat} (G : SimpleGraph (Fin n))
    (T V : Finset (Fin n)) (rows : Fin n → Finset (Fin n))
    (hV : V.card = 4) (hTV : Disjoint T V)
    (hRowIndependent : ∀ y ∈ T, G.IsIndepSet (rows y))
    (hRowLeaves : ∀ y ∈ T, 3 ≤ (V ∩ rows y).card)
    (hRetain : ∀ y ∈ T, ∀ x ∈ T, G.Adj y x → x ∈ rows y)
    (hDegree : ∀ x ∈ T, ((T ∪ V).filter (G.Adj x)).card = 3)
    (hLeafCap : ∀ x ∈ T, (V.filter (G.Adj x)).card ≤ 2)
    {x u v : Fin n} (hx : x ∈ T) (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (hxu : G.Adj x u) (hxv : G.Adj x v) : False := by
  have hNoT : T.filter (G.Adj x) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy hxy
    have hChosen : x ∈ rows y := hRetain y hy x hx hxy.symm
    exact four_leaf_row_excludes_double_mate G V (rows y) x u v hV hu hv huv
      (hRowIndependent y hy) (hRowLeaves y hy) hxu hxv hChosen
  have hDegreeX := hDegree x hx
  rw [filter_union, card_union_of_disjoint
    (hTV.mono (filter_subset _ _) (filter_subset _ _)), hNoT] at hDegreeX
  have hCap := hLeafCap x hx
  simp only [card_empty, Nat.zero_add] at hDegreeX
  omega

end Erdos151.Order67
