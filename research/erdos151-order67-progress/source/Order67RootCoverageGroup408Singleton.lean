import Order67RootCoverageGroup408Geometry
import Order67RootCoverageGroup408Arithmetic

/-! Local exclusion of grade nine at a singly attached old vertex. -/
namespace Erdos151.Order67.RootCoverageGroup408

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors degreeSixLabel_grade)

private theorem selected_kind (rows : Rows) (S : Finset Vertex)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    outsideSelected S ⊆ B ∨ outsideSelected S ⊆ A ∨ outsideSelected S = {0, 5} :=
  outsideSupportKind (outsideSelected S) (fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha))

private theorem local_grade_sum {rows : Rows} {spokes : Vertex → Nat}
    (bounds : Bounds outside rows spokes)
    (hRows : ∀ i : Old, (rows i).card ≤ 3)
    (hHot : (B.filter fun j => 5 ≤ (neighbors outside rows (outsideVertex j)).card).card ≤ 3)
    (S : Finset Vertex) (hRoot : rootVertex ∉ S)
    (hKind : outsideSelected S ⊆ B ∨ outsideSelected S ⊆ A ∨ outsideSelected S = {0, 5}) :
    (∑ v ∈ S, (degreeSixLabel outside rows spokes).grade v) ≤ 9 * S.card + 3 := by
  let g := (degreeSixLabel outside rows spokes).grade
  let O := oldSelected S
  let U := outsideSelected S
  let H := B.filter fun j => 5 ≤ (neighbors outside rows (outsideVertex j)).card
  have hCap (v : Vertex) (hd : (neighbors outside rows v).card ≤ 4) : g v ≤ 9 := by
    have hc := bounds.spokes_le_cap outside v
    change (degreeSixLabel outside rows spokes).grade v ≤ 9
    rw [degreeSixLabel_grade]
    unfold zeroMarkDegreeFiveSpokeCap at hc
    split at hc <;> (try split at hc) <;> omega
  have hOldSum : (∑ i ∈ O, g (oldVertex i)) ≤ 9 * O.card := by
    calc
      _ ≤ ∑ _ ∈ O, (9 : Nat) := by
        refine sum_le_sum fun i _ => hCap _ ?_
        rw [degree_old]
        have := hRows i
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hOutsideSum : (∑ j ∈ U, g (outsideVertex j)) ≤ 9 * U.card + 3 := by
    rcases hKind with hU | hU | hU
    · have hAtMost : (U.filter fun j => j ∈ H).card ≤ 3 :=
        (card_le_card fun _ hj => (mem_filter.mp hj).2).trans hHot
      calc
        _ ≤ ∑ j ∈ U, (9 + if j ∈ H then 1 else 0) := by
          apply sum_le_sum
          intro j hj
          by_cases hJ : j ∈ H
          · rw [if_pos hJ]
            exact bounds.grade (outsideVertex j)
          · rw [if_neg hJ, Nat.add_zero]
            have hlt : ¬ 5 ≤ (neighbors outside rows (outsideVertex j)).card :=
              fun h => hJ (mem_filter.mpr ⟨hU hj, h⟩)
            exact hCap _ (by omega)
        _ = 9 * U.card + (U.filter fun j => j ∈ H).card := by
          rw [sum_add_distrib, ← sum_filter]
          simp [Nat.mul_comm]
        _ ≤ _ := Nat.add_le_add_left hAtMost _
    · have hSize : U.card ≤ 3 := (card_le_card hU).trans A_card.le
      have hSumBound : (∑ j ∈ U, g (outsideVertex j)) ≤ 10 * U.card := by
        simpa [Nat.mul_comm] using
          (sum_le_sum (s := U) (fun j _ => bounds.grade (outsideVertex j)) :
            (∑ j ∈ U, g (outsideVertex j)) ≤ ∑ _ ∈ U, 10)
      omega
    · have hSize : U.card = 2 := by unfold U; rw [hU]; decide
      have hSumBound : (∑ j ∈ U, g (outsideVertex j)) ≤ 10 * U.card := by
        simpa [Nat.mul_comm] using
          (sum_le_sum (s := U) (fun j _ => bounds.grade (outsideVertex j)) :
            (∑ j ∈ U, g (outsideVertex j)) ≤ ∑ _ ∈ U, 10)
      omega
  have hSplit := sum_selected S g
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  have hCard := selected_card S
  rw [if_neg hRoot, Nat.zero_add] at hCard
  change (∑ v ∈ S, g v) = (∑ i ∈ O, g (oldVertex i)) + ∑ j ∈ U, g (outsideVertex j) at hSplit
  change S.card = O.card + U.card at hCard
  change (∑ v ∈ S, g v) ≤ _
  omega

private theorem outside_excess_lower (rows : Rows) (S : Finset Vertex)
    (hLarge : 3 ≤ (outsideSelected S).card)
    (hKind : outsideSelected S ⊆ B ∨ outsideSelected S ⊆ A ∨ outsideSelected S = {0, 5}) :
    2 * ((outsideSelected S).card - 2) + ((outsideSelected S).card - 3) ≤
      ∑ j ∈ univ \ outsideSelected S, ((S ∩ neighbors outside rows (outsideVertex j)).card - 2) := by
  let U := outsideSelected S
  let e := fun j => (S ∩ neighbors outside rows (outsideVertex j)).card - 2
  change 3 ≤ U.card at hLarge
  change 2 * (U.card - 2) + (U.card - 3) ≤ ∑ j ∈ univ \ U, e j
  rcases hKind with hU | hU | hU
  · have hSat : 2 * (U.card - 2) ≤ ∑ j ∈ saturated, e j := by
      calc
        _ = ∑ _ ∈ saturated, (U.card - 2) := by rw [sum_const, smul_eq_mul, saturated_card]
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          dsimp [e]
          rw [cross_outside, cross_B_saturated hU hj]
          change U.card - 2 ≤ U.card + attachments rows (oldSelected S) j - 2
          omega
    have hFive : U.card - 3 ≤ e 5 := by
      dsimp [e]
      rw [cross_outside, cross_B_A5 hU]
      change U.card - 3 ≤ U.card - (if (0 : Outside) ∈ U then 1 else 0) +
        attachments rows (oldSelected S) 5 - 2
      by_cases he : (0 : Outside) ∈ U <;> simp only [he, if_true, if_false] <;> omega
    have hSub : A ⊆ univ \ U := fun j hj =>
      mem_sdiff.mpr ⟨mem_univ _, fun hju => Finset.disjoint_left.mp disjoint_sides (hU hju) hj⟩
    have hA := sum_le_sum_of_subset_of_nonneg (f := e) hSub (fun _ _ _ => Nat.zero_le _)
    rw [show A = insert 5 saturated by decide +kernel,
      sum_insert (by decide : (5 : Outside) ∉ saturated)] at hA
    omega
  · have hCard : U.card = 3 := by
      have hLe := card_le_card hU
      change U.card ≤ A.card at hLe
      rw [A_card] at hLe
      omega
    have hEq : U = A := eq_of_subset_of_card_le hU (by rw [A_card, hCard])
    have hSub : regular ⊆ univ \ U := by
      intro j hj
      refine mem_sdiff.mpr ⟨mem_univ _, fun hju => ?_⟩
      have hjB : j ∈ B := (mem_erase.mp hj).2
      exact Finset.disjoint_left.mp disjoint_sides hjB (hU hju)
    have hReg : 4 ≤ ∑ j ∈ regular, e j := by
      calc
        _ = ∑ _ ∈ regular, (1 : Nat) := by simp [regular_card]
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          dsimp [e]
          rw [cross_outside]
          change 1 ≤ outsideCross U j + attachments rows (oldSelected S) j - 2
          rw [hEq]
          have ht : ∀ j ∈ regular, outsideCross A j = 3 := by decide +kernel
          rw [ht j hj]
          omega
    have hBudget := sum_le_sum_of_subset_of_nonneg (f := e) hSub (fun _ _ _ => Nat.zero_le _)
    omega
  · have hCard : U.card = 2 := by unfold U; rw [hU]; decide
    omega

private theorem local_excess_lower {rows : Rows} {spokes : Vertex → Nat} (x : Old) (S : Finset Vertex)
    (hLarge : 3 ≤ (outsideSelected S).card)
    (hKind : outsideSelected S ⊆ B ∨ outsideSelected S ⊆ A ∨ outsideSelected S = {0, 5}) :
    2 * ((outsideSelected S).card - 2) + ((outsideSelected S).card - 3) +
      (if rootVertex ∈ S then 0 else (oldSelected S).card - 2) ≤
      (degreeSixLabel outside rows spokes).excess (oldVertex x) S := by
  let D := (univ \ S).erase (oldVertex x)
  let e := fun v => (S ∩ neighbors outside rows v).card - 2
  have hE : (degreeSixLabel outside rows spokes).excess (oldVertex x) S = ∑ v ∈ D, e v := by
    simp only [DegreeSixLabel.excess, DegreeSixLabel.crossings, degreeSixLabel_neighbors, D, e,
      inter_comm]
  have hD : outsideSelected D = univ \ outsideSelected S := by
    ext j
    simp [outsideSelected, D]
  have hOutside := outside_excess_lower rows S hLarge hKind
  change 2 * ((outsideSelected S).card - 2) + ((outsideSelected S).card - 3) ≤
    ∑ j ∈ univ \ outsideSelected S, e (outsideVertex j) at hOutside
  have hRNe : rootVertex ≠ oldVertex x := by simp [rootVertex, oldVertex]
  have hRootSum : (if rootVertex ∈ D then e rootVertex else 0) =
      if rootVertex ∈ S then 0 else (oldSelected S).card - 2 := by
    by_cases hr : rootVertex ∈ S <;> simp [D, hRNe, e, hr, cross_root]
  rw [hE, sum_selected, hRootSum, hD]
  omega

theorem no_singleton_row {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (bounds : Bounds outside rows spokes)
    (hRows : ∀ i : Old, (rows i).card ≤ 3)
    (hHot : (B.filter fun j => 5 ≤ (neighbors outside rows (outsideVertex j)).card).card ≤ 3)
    (hSingle : (rows x).card = 1)
    {m : Nat} {S : Finset Vertex}
    (h : DegreeSixRowCandidate (degreeSixLabel outside rows spokes) (oldVertex x) m S) :
    False := by
  let L := degreeSixLabel outside rows spokes
  let O := oldSelected S
  let U := outsideSelected S
  let r : Bool := decide (rootVertex ∈ S)
  let p := L.crossings (oldVertex x) S
  have hInd (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun hAdj => h.independent i hi j hj
      (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, hAdj⟩)
  have hSide := selected_kind rows S hInd
  have hCount : S.card = (if r then 1 else 0) + O.card + U.card := by
    simpa only [r, decide_eq_true_eq] using selected_card S
  have hP : p = (if r then 1 else 0) + (rows x ∩ U).card := by
    simpa only [p, L, r, DegreeSixLabel.crossings, degreeSixLabel_neighbors, decide_eq_true_eq,
      inter_comm] using cross_old rows S x
  have hPBound : p ≤ (if r then 1 else 0) + 1 := by
    have hCard : (rows x ∩ U).card ≤ 1 := (card_le_card inter_subset_left).trans hSingle.le
    omega
  have hOld : O.card ≤ 4 := by
    have hNe : O ≠ univ := by
      intro heq
      have hxO : x ∈ O := heq.symm ▸ mem_univ x
      exact h.center_omitted ((mem_filter.mp hxO).2)
    have hc : O.card ≤ 5 := by simpa using card_le_univ O
    have hCardNe : O.card ≠ 5 := fun heq => hNe (O.eq_univ_of_card (by simpa using heq))
    omega
  have hDisjoint : r = true → O.card = 0 := by
    intro hr
    have hRoot : rootVertex ∈ S := of_decide_eq_true hr
    have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hInd _ hRoot _ (mem_filter.mp hi).2 (adj_root_old rows i)
    simp [hEmpty]
  have hOut : U.card ≤ 5 := by
    rcases hSide with hB | hA | hPair
    · exact (card_le_card hB).trans B_card.le
    · exact (card_le_card hA).trans (A_card.le.trans (by decide))
    · unfold U
      rw [hPair]
      decide
  have hE : 3 ≤ U.card → 2 * (U.card - 2) + (U.card - 3) +
      (if r then 0 else O.card - 2) ≤ L.excess (oldVertex x) S := by
    intro hLarge
    simpa only [r, decide_eq_true_eq] using
      (local_excess_lower (spokes := spokes) x S hLarge hSide)
  have hGrade : (∑ v ∈ S, L.grade v) ≤ 10 * S.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := S) (fun v _ => bounds.grade v) :
        (∑ v ∈ S, L.grade v) ≤ ∑ _ ∈ S, 10)
  have hGradeNoRoot : r = false → (∑ v ∈ S, L.grade v) ≤ 9 * S.card + 3 := fun hr =>
    local_grade_sum bounds hRows hHot S (of_decide_eq_false hr) hSide
  exact (not_lt_of_ge h.raw)
    (singleton_terminal_arithmetic m S.card p O.card U.card (L.excess (oldVertex x) S)
      (∑ v ∈ S, L.grade v) r h.moves hPBound h.width hCount hOld hDisjoint hOut hE
      hGrade hGradeNoRoot)

end Erdos151.Order67.RootCoverageGroup408
