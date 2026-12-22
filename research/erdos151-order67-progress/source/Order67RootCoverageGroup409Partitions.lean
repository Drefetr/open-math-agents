import Order67RootCoverageGroup409
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Powerset

/-! A finite rooted cover of the capacity-two partitions in topology 409. -/
namespace Erdos151.Order67.RootCoverageGroup409

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph Blocker rowsOfMasks)

private def representativeMasks : Fin 12 → Old → Nat := ![
  ![0, 0, 0, 1, 1],
  ![0, 0, 1, 1, 2],
  ![0, 0, 1, 2, 3],
  ![0, 1, 1, 2, 2],
  ![0, 1, 1, 2, 4],
  ![0, 1, 1, 2, 6],
  ![0, 1, 1, 6, 6],
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 4, 7],
  ![0, 1, 2, 5, 6],
  ![1, 1, 2, 2, 4],
  ![1, 1, 2, 4, 6]]

def representativeRows (r : Fin 12) : Rows := rowsOfMasks (representativeMasks r)

private def prefixOrders : Fin 25 → Outside → Outside := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![1, 0, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![1, 2, 0, 3, 4, 5, 6, 7],
  ![0, 2, 1, 3, 4, 5, 6, 7],
  ![2, 0, 1, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![1, 2, 3, 0, 4, 5, 6, 7],
  ![0, 2, 3, 1, 4, 5, 6, 7],
  ![2, 0, 3, 1, 4, 5, 6, 7],
  ![0, 1, 3, 2, 4, 5, 6, 7],
  ![2, 3, 0, 1, 4, 5, 6, 7],
  ![0, 3, 1, 2, 4, 5, 6, 7],
  ![3, 0, 1, 2, 4, 5, 6, 7],
  ![1, 2, 3, 4, 0, 5, 6, 7],
  ![0, 2, 3, 4, 1, 5, 6, 7],
  ![2, 0, 3, 4, 1, 5, 6, 7],
  ![0, 1, 3, 4, 2, 5, 6, 7],
  ![2, 3, 0, 4, 1, 5, 6, 7],
  ![0, 3, 1, 4, 2, 5, 6, 7],
  ![3, 0, 1, 4, 2, 5, 6, 7],
  ![2, 3, 4, 0, 1, 5, 6, 7],
  ![0, 3, 4, 1, 2, 5, 6, 7],
  ![3, 0, 4, 1, 2, 5, 6, 7],
  ![3, 4, 0, 1, 2, 5, 6, 7]]

private def imageOutsideOrders : Fin 6 → Outside → Outside := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 2, 1, 3, 4, 5, 6, 7],
  ![1, 0, 2, 3, 4, 5, 6, 7],
  ![1, 2, 0, 3, 4, 5, 6, 7],
  ![2, 0, 1, 3, 4, 5, 6, 7],
  ![2, 1, 0, 3, 4, 5, 6, 7]]

private def imageOldOrders : Fin 9 → Old → Old := ![
  ![0, 1, 2, 3, 4],
  ![0, 3, 1, 2, 4],
  ![0, 3, 4, 1, 2],
  ![0, 1, 4, 2, 3],
  ![0, 4, 1, 2, 3],
  ![0, 1, 3, 2, 4],
  ![4, 0, 1, 2, 3],
  ![2, 0, 1, 3, 4],
  ![2, 3, 4, 0, 1]]

private def imageCodes : List (Fin 12 × Fin 6 × Fin 9) := [
  (3, 0, 0),
  (4, 0, 0),
  (5, 0, 0),
  (3, 1, 0),
  (5, 1, 0),
  (6, 0, 0),
  (4, 2, 1),
  (5, 2, 1),
  (7, 0, 0),
  (4, 4, 2),
  (7, 1, 3),
  (7, 3, 4),
  (8, 0, 0),
  (9, 0, 0),
  (5, 4, 2),
  (9, 1, 5),
  (3, 3, 0),
  (5, 3, 0),
  (6, 2, 0),
  (5, 5, 2),
  (9, 3, 5),
  (6, 4, 2),
  (10, 0, 0),
  (10, 1, 3),
  (11, 0, 0),
  (10, 3, 6),
  (11, 2, 7),
  (11, 4, 8),
  (1, 0, 0),
  (1, 2, 3),
  (2, 0, 0),
  (3, 0, 0),
  (0, 0, 0)]

private def blockers : List (Blocker 12) :=
  imageCodes.map fun ⟨r, q, p⟩ => ⟨r, imageOutsideOrders q, imageOldOrders p⟩

private theorem prefixOrders_approved : ∀ k,
    (∀ i j, prefixOrders k i = prefixOrders k j → i = j) ∧
      (∀ i j, outside.Adj (prefixOrders k i) (prefixOrders k j) ↔ outside.Adj i j) := by
  decide +kernel

private theorem prefixOrders_cover : ∀ Q : Finset Outside,
    Q ⊆ leftSide → 1 ≤ Q.card → Q.card ≤ 3 →
      ∃ k, ∀ j, j ∈ Q ↔ (prefixOrders k j).val < Q.card := by
  decide +kernel

private theorem blockers_approved : blockers.all (Blocker.approved outside) = true := by
  decide +kernel

private def maskSequences : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | count + 1, bound, lower => (List.range bound).flatMap fun mask =>
      if lower ≤ mask then (maskSequences count bound mask).map (mask :: ·) else []

private theorem maskSequences_complete (xs : List Nat) (bound lower : Nat)
    (hEach : ∀ m ∈ xs, lower ≤ m ∧ m < bound)
    (hSorted : xs.Pairwise (· ≤ ·)) : xs ∈ maskSequences xs.length bound lower := by
  induction xs generalizing lower with
  | nil => simp [maskSequences]
  | cons m xs ih =>
    obtain ⟨hLo, hHi⟩ := hEach m (List.mem_cons_self ..)
    simp only [maskSequences, List.length_cons]
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_range.mpr hHi, ?_⟩
    rw [if_pos hLo]
    refine List.mem_map.mpr ⟨xs, ih m ?_ (List.pairwise_cons.mp hSorted).2, rfl⟩
    intro j hj
    exact ⟨(List.pairwise_cons.mp hSorted).1 j hj, (hEach j (List.mem_cons_of_mem m hj)).2⟩

private def nonemptyCount (xs : List Nat) : Nat := xs.countP fun m => m != 0

private def columnCount (xs : List Nat) (j : Nat) : Nat := xs.countP fun m => m.testBit j

private def partitions : List (List Nat) :=
  ([1, 2, 3] : List Nat).flatMap fun k =>
    (maskSequences 5 (2 ^ k) 0).filter fun xs =>
      decide (k + 1 ≤ nonemptyCount xs) && (List.range k).all fun j => decide (columnCount xs j ≤ 2)

private def approvedPatterns : List (List Nat) :=
  blockers.map fun b => List.ofFn (rootMaskCode ∘ b.rows representativeRows)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partitions_checked : partitions.all (fun xs => decide (xs ∈ approvedPatterns)) = true := by
  decide +kernel

theorem partitions_count : partitions.length = 33 := by decide +kernel

private theorem root_image_iso (b : Blocker 12) (h : b.approved outside = true) :
    ∃ f : graph outside (representativeRows b.representative) ≃g graph outside (b.rows representativeRows),
      f 13 = 13 := by
  obtain ⟨hOutside, hOld, hAdj⟩ := of_decide_eq_true h
  let q := Equiv.ofBijective b.outsidePerm ⟨fun _ _ => hOutside _ _,
    Finite.surjective_of_injective (fun _ _ => hOutside _ _)⟩
  let p := Equiv.ofBijective b.oldOrder ⟨fun _ _ => hOld _ _,
    Finite.surjective_of_injective (fun _ _ => hOld _ _)⟩
  let e : outside ≃g outside :=
    { toEquiv := q
      map_rel_iff' := by
        intro i j
        change outside.Adj (b.outsidePerm i) (b.outsidePerm j) ↔ outside.Adj i j
        exact decide_eq_decide.mp (hAdj i j) }
  have hRows (i : Old) :
      (representativeRows b.representative i).map e.toEquiv.toEmbedding = b.rows representativeRows (p.symm i) := by
    have hOld' : b.oldOrder (p.symm i) = i := p.apply_symm_apply i
    ext j
    simp only [Blocker.rows, hOld', mem_map, mem_image]
    rfl
  exact ⟨rootMaskFinGraphIso e p.symm hRows, rootMaskFinGraphIso_root e p.symm hRows⟩

private theorem listCount_eq (r : Rows) (p : Nat → Bool) :
    (List.ofFn (rootMaskCode ∘ r)).countP p =
      (univ.filter fun i : Old => p (rootMaskCode (r i))).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  rfl

private theorem nonempty_count (r : Rows) :
    nonemptyCount (List.ofFn (rootMaskCode ∘ r)) = (univ.filter fun i => (r i).Nonempty).card := by
  unfold nonemptyCount
  rw [listCount_eq]
  congr 1
  ext i
  have hZero : rootMaskCode (∅ : Finset Outside) = 0 := by decide +kernel
  by_cases hi : r i = ∅
  · simp [hi, hZero]
  · have hCode : rootMaskCode (r i) ≠ 0 := fun h =>
      hi (rootMaskCode_injective (h.trans hZero.symm))
    simp [hCode, nonempty_iff_ne_empty, hi]

private theorem column_count (r : Rows) (j : Outside) :
    columnCount (List.ofFn (rootMaskCode ∘ r)) j.val = (univ.filter fun i => j ∈ r i).card := by
  simp only [columnCount, listCount_eq, rootMaskCode_testBit, decide_eq_true_eq]

private theorem prefix_mask_bound : ∀ (k : Fin 4) (r : Finset Outside),
    (∀ j ∈ r, j.val < k.val) → rootMaskCode r < 2 ^ k.val := by
  decide +kernel

private theorem filtered_old_card (e : Equiv.Perm Old)
    (P Q : Old → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q (e i)) :
    (univ.filter P).card = (univ.filter Q).card := by
  have hMap : (univ.filter P).map e.toEmbedding = univ.filter Q := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    constructor
    · intro hi
      obtain ⟨k, hk, hki⟩ := mem_map.mp hi
      have he : k = i := e.injective hki
      subst k
      exact mem_filter.mpr ⟨mem_univ _, (h i).mp (mem_filter.mp hk).2⟩
    · intro hi
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (h i).mpr (mem_filter.mp hi).2⟩, rfl⟩
  rw [← hMap, card_map]

private theorem represented_of_prefix {rows : Rows} (k : Fin 4) (hk : 0 < k.val)
    (hSorted : Monotone (rootMaskCode ∘ rows))
    (hEach : ∀ i j, j ∈ rows i → j.val < k.val)
    (hColumn : ∀ j, (univ.filter fun i => j ∈ rows i).card ≤ 2)
    (hCount : k.val + 1 ≤ (univ.filter fun i => (rows i).Nonempty).card) :
    ∃ r : Fin 12, ∃ f : graph outside (representativeRows r) ≃g graph outside rows, f 13 = 13 := by
  let xs := List.ofFn (rootMaskCode ∘ rows)
  have hLength : xs.length = 5 := by simp [xs]
  have hLists : xs ∈ maskSequences 5 (2 ^ k.val) 0 := by
    rw [← hLength]
    apply maskSequences_complete
    · intro m hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨Nat.zero_le _, prefix_mask_bound k (rows i) (hEach i)⟩
    · exact List.pairwise_ofFn.mpr fun _ _ h => hSorted h.le
  have hPart : xs ∈ partitions := by
    apply List.mem_flatMap.mpr
    refine ⟨k.val, ?_, List.mem_filter.mpr ⟨hLists, ?_⟩⟩
    · simp
      have := k.isLt
      omega
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (by simpa only [xs, nonempty_count] using hCount), ?_⟩
      apply List.all_eq_true.mpr
      intro j hj
      have hlt := List.mem_range.mp hj
      let J : Outside := ⟨j, by have := k.isLt; omega⟩
      exact decide_eq_true (calc
        columnCount xs j = (univ.filter fun i => J ∈ rows i).card := column_count rows J
        _ ≤ 2 := hColumn J)
  obtain ⟨b, hb, hRows⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp partitions_checked xs hPart))
  have hEq : b.rows representativeRows = rows := by
    have hCode : rootMaskCode ∘ b.rows representativeRows = rootMaskCode ∘ rows := List.ofFn_injective hRows
    exact funext fun i => rootMaskCode_injective (congrFun hCode i)
  rw [← hEq]
  exact ⟨b.representative, root_image_iso b (List.all_eq_true.mp blockers_approved b hb)⟩

/-- Every actual optimistic witness in this outside topology is rooted-isomorphic
to one of the twelve small raw-cut cases. -/
theorem represented_of_witness {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : RootCoverageCircuit.Witnesses outside rows selected rank) :
    ∃ r : Fin 12, ∃ f : graph outside (representativeRows r) ≃g graph outside rows, f 13 = 13 := by
  obtain ⟨U, hU, hTwo, hFour, hRow, hCol, hCount⟩ := global_mask_structure h
  let Q := leftSide \ U
  have hQ : Q ⊆ leftSide := sdiff_subset
  have hQSize : Q.card + U.card = 5 := by
    have hLeft : leftSide.card = 5 := by decide +kernel
    simpa only [Q, inter_eq_right.mpr hU, hLeft] using card_sdiff_add_card_inter leftSide U
  let k : Fin 4 := ⟨Q.card, by omega⟩
  obtain ⟨a, ha⟩ := prefixOrders_cover Q hQ (by omega) (by omega)
  obtain ⟨hInj, hAdj⟩ := prefixOrders_approved a
  let e : outside ≃g outside :=
    { toEquiv := Equiv.ofBijective (prefixOrders a) ⟨fun _ _ => hInj _ _, Finite.surjective_of_injective (fun _ _ => hInj _ _)⟩
      map_rel_iff' := hAdj _ _ }
  obtain ⟨moved, p, hp, hSorted⟩ := root_mask_exists_sorted_rows e rows
  have hEach (i : Old) (j : Outside) (hj : j ∈ moved i) : j.val < k.val := by
    obtain ⟨v, rfl⟩ := p.surjective i
    rw [← hp v] at hj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
    exact (ha x).mp (hRow v hx)
  have hCol' (j : Outside) : (univ.filter fun i => j ∈ moved i).card ≤ 2 := by
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective j
    rw [← filtered_old_card p (fun i => x ∈ rows i) (fun i => e.toEquiv x ∈ moved i)
      (fun i => by rw [← hp i, mem_map_equiv, e.toEquiv.symm_apply_apply])]
    exact hCol x
  have hNonempty : (univ.filter fun i => (rows i).Nonempty).card =
      (univ.filter fun i => (moved i).Nonempty).card := by
    apply filtered_old_card p
    intro i
    rw [← hp i]
    simp
  have hMovedCount : k.val + 1 ≤ (univ.filter fun i => (moved i).Nonempty).card := by
    rw [← hNonempty]
    change Q.card + 1 ≤ _
    have hEq : Q.card + 1 = 6 - U.card := by omega
    rwa [hEq]
  obtain ⟨r, f, hf⟩ := represented_of_prefix k (by change 0 < Q.card; omega)
    hSorted hEach hCol' hMovedCount
  let g := rootMaskFinGraphIso e p hp
  have hg : g 13 = 13 := rootMaskFinGraphIso_root e p hp
  have hInv : g.symm 13 = 13 := g.injective (by rw [g.apply_symm_apply, hg])
  exact ⟨r, f.trans g.symm, by change g.symm (f 13) = 13; rw [hf, hInv]⟩

end Erdos151.Order67.RootCoverageGroup409
