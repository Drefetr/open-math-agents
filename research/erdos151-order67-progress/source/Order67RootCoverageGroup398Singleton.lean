import Order67RootCoverageGroup398Geometry
import Order67RootCoverageGroup398Arithmetic

/-! Physical projection of a grade-nine singleton to its sole mixed
terminal rank under the stated outside grade caps. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors degreeSixLabel_grade)

def gradeTenColumns (rows : Rows) (U : Finset Outside) : Finset Outside :=
  U.filter fun j => 5 ≤ (neighbors outside rows (outsideVertex j)).card

structure SingletonGeometry (rows : Rows) : Prop where
  oldWidth : ∀ i : Old, (rows i).card ≤ 3
  majorHot : (gradeTenColumns rows B).card ≤ 3
  specialHot : 5 ≤ (neighbors outside rows (outsideVertex 0)).card →
    (gradeTenColumns rows B).card ≤ 2 ∧
      (¬ 5 ≤ (neighbors outside rows (outsideVertex 5)).card ∨
        ¬ 5 ≤ (neighbors outside rows (outsideVertex 6)).card)

private theorem grade_sum_limit {rows : Rows} {spokes : Vertex → Nat}
    (bounds : Bounds outside rows spokes) (hRows : ∀ i : Old, (rows i).card ≤ 3)
    (S : Finset Vertex) (k : Nat) (hHot : (gradeTenColumns rows (outsideSelected S)).card ≤ k) :
    (∑ v ∈ S, (degreeSixLabel outside rows spokes).grade v) ≤
      9 * S.card + (if rootVertex ∈ S then 1 else 0) + k := by
  let g := (degreeSixLabel outside rows spokes).grade
  let O := oldSelected S
  let U := outsideSelected S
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
  have hOutSum : (∑ j ∈ U, g (outsideVertex j)) ≤ 9 * U.card + k := by
    calc
      _ ≤ ∑ j ∈ U, (9 + if 5 ≤ (neighbors outside rows (outsideVertex j)).card then 1 else 0) := by
        apply sum_le_sum
        intro j _
        split
        · exact bounds.grade (outsideVertex j)
        · have h := ‹¬ 5 ≤ (neighbors outside rows (outsideVertex j)).card›
          exact hCap _ (by omega)
      _ = 9 * U.card + (gradeTenColumns rows U).card := by
        rw [sum_add_distrib, ← sum_filter]
        simp [gradeTenColumns, Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left hHot _
  have hSplit := sum_selected S g
  have hCard := selected_card S
  change (∑ v ∈ S, g v) = (if rootVertex ∈ S then g rootVertex else 0) +
    (∑ i ∈ O, g (oldVertex i)) + ∑ j ∈ U, g (outsideVertex j) at hSplit
  change S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card at hCard
  change (∑ v ∈ S, g v) ≤ _
  by_cases hRoot : rootVertex ∈ S <;> simp only [hRoot, if_true, if_false, Nat.zero_add] at *
  · have := bounds.grade rootVertex
    change g rootVertex ≤ 10 at this
    omega
  · omega

private theorem kind_hot_bound {rows : Rows} (hG : SingletonGeometry rows) (U : Finset Outside)
    (hKind : U ⊆ B ∨ U ⊆ A ∨ U = {0, 5} ∨ U = {0, 6} ∨ U = {0, 5, 6}) :
    (gradeTenColumns rows U).card ≤ 3 := by
  rcases hKind with hB | hA | h5 | h6 | hAll
  · have hSub : gradeTenColumns rows U ⊆ gradeTenColumns rows B :=
      fun j hj => mem_filter.mpr ⟨hB (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
    exact (card_le_card hSub).trans hG.majorHot
  · exact (card_le_card ((filter_subset _ _).trans hA)).trans A_card.le
  · exact (card_le_card (filter_subset _ _)).trans (by rw [h5]; decide)
  · exact (card_le_card (filter_subset _ _)).trans (by rw [h6]; decide)
  · exact (card_le_card (filter_subset _ _)).trans (by rw [hAll]; decide)

private theorem kind_hot_at_zero {rows : Rows} (hG : SingletonGeometry rows) (U : Finset Outside)
    (hKind : U ⊆ B ∨ U ⊆ A ∨ U = {0, 5} ∨ U = {0, 6} ∨ U = {0, 5, 6})
    (hSize : U.card = 3) (h0 : (0 : Outside) ∈ U) :
    (gradeTenColumns rows U).card ≤ 2 := by
  have hSkip (j : Outside) (hj : j ∈ U) (hCold : ¬ 5 ≤ (neighbors outside rows (outsideVertex j)).card) :
      (gradeTenColumns rows U).card ≤ 2 := by
    have hSub : gradeTenColumns rows U ⊆ U.erase j := by
      intro v hv
      obtain ⟨hu, hv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun heq => hCold (heq ▸ hv), hu⟩
    exact (card_le_card hSub).trans (by rw [card_erase_of_mem hj, hSize])
  by_cases hHot : 5 ≤ (neighbors outside rows (outsideVertex 0)).card
  · obtain ⟨hBHot, hWeak⟩ := hG.specialHot hHot
    rcases hKind with hB | hA | h5 | h6 | hAll
    · have hSub : gradeTenColumns rows U ⊆ gradeTenColumns rows B :=
        fun j hj => mem_filter.mpr ⟨hB (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
      exact (card_le_card hSub).trans hBHot
    · exact False.elim ((show (0 : Outside) ∉ A by decide) (hA h0))
    · exact (card_le_card (filter_subset _ _)).trans (by rw [h5]; decide)
    · exact (card_le_card (filter_subset _ _)).trans (by rw [h6]; decide)
    · rcases hWeak with h5 | h6
      · exact hSkip 5 (by rw [hAll]; decide) h5
      · exact hSkip 6 (by rw [hAll]; decide) h6
  · exact hSkip 0 h0 hHot

private theorem outside_excess_table : ∀ U : Finset Outside,
    (∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) → U ≠ {0, 5, 6} → 3 ≤ U.card →
      (if (0 : Outside) ∈ U then (U.card - 2) + 2 * (U.card - 3) else 3 * (U.card - 2)) ≤
        ∑ j ∈ univ \ U, (outsideCross U j - 2) := by decide +kernel

private theorem excess_projection {rows : Rows} {spokes : Vertex → Nat} (x : Old) (S : Finset Vertex) :
    (∑ j ∈ univ \ outsideSelected S, (outsideCross (outsideSelected S) j - 2)) +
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
  have hOutside : (∑ j ∈ univ \ outsideSelected S, (outsideCross (outsideSelected S) j - 2)) ≤
      ∑ j ∈ univ \ outsideSelected S, e (outsideVertex j) := by
    apply sum_le_sum
    intro j _
    dsimp [e]
    rw [cross_outside]
    omega
  have hRNe : rootVertex ≠ oldVertex x := by simp [rootVertex, oldVertex]
  have hRootSum : (if rootVertex ∈ D then e rootVertex else 0) =
      if rootVertex ∈ S then 0 else (oldSelected S).card - 2 := by
    by_cases hr : rootVertex ∈ S <;> simp [D, hRNe, e, hr, cross_root]
  rw [hE, sum_selected, hRootSum, hD]
  omega

/-- Exact projected terminal at a singly attached old vertex of grade nine.
The hypothesis on the capped outside columns is isolated for reuse. -/
theorem singleton_terminal_is_mixed {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (bounds : Bounds outside rows spokes) (hG : SingletonGeometry rows) (hSingle : (rows x).card = 1)
    {m : Nat} {S : Finset Vertex}
    (h : DegreeSixRowCandidate (degreeSixLabel outside rows spokes) (oldVertex x) m S) :
    m = 1 ∧ rootVertex ∈ S ∧ outsideSelected S = {0, 5, 6} ∧
      S.card = 4 ∧ (degreeSixLabel outside rows spokes).excess (oldVertex x) S = 0 ∧
      (∑ v ∈ S, (degreeSixLabel outside rows spokes).grade v) = 39 := by
  let L := degreeSixLabel outside rows spokes
  let O := oldSelected S
  let U := outsideSelected S
  let r : Bool := decide (rootVertex ∈ S)
  let mix : Bool := decide (U = {0, 5, 6})
  let special : Bool := decide ((0 : Outside) ∈ U)
  let p := L.crossings (oldVertex x) S
  have hInd (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun hAdj => h.independent i hi j hj
      (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, hAdj⟩)
  have hIndU : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j := fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hKind := outsideSupportKind U hIndU
  have hCount : S.card = (if r then 1 else 0) + O.card + U.card := by
    simpa only [r, decide_eq_true_eq] using selected_card S
  have hP : p = (if r then 1 else 0) + (rows x ∩ U).card := by
    simpa only [p, L, r, DegreeSixLabel.crossings, degreeSixLabel_neighbors, decide_eq_true_eq,
      inter_comm] using cross_old rows S x
  have hPBound : p ≤ (if r then 1 else 0) + 1 := by
    have hCard : (rows x ∩ U).card ≤ 1 := (card_le_card inter_subset_left).trans hSingle.le
    omega
  have hxO : x ∉ O := fun hx => h.center_omitted (mem_filter.mp hx).2
  have hOld : O.card ≤ 4 := by
    have hNe : O ≠ univ := by
      intro heq
      exact hxO (heq.symm ▸ mem_univ x)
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
    rcases hKind with hB | hA | h5 | h6 | hAll
    · exact (card_le_card hB).trans B_card.le
    · exact (card_le_card hA).trans (A_card.le.trans (by decide))
    · rw [h5]
      decide
    · rw [h6]
      decide
    · rw [hAll]
      decide
  have hMix : mix = true → U.card = 3 ∧ special = true := by
    intro hMix
    have hu : U = {0, 5, 6} := of_decide_eq_true hMix
    rw [hu]
    exact ⟨by decide, decide_eq_true (hu.symm ▸ (by decide : (0 : Outside) ∈ ({0, 5, 6} : Finset Outside)))⟩
  have hE := excess_projection (rows := rows) (spokes := spokes) x S
  change (∑ j ∈ univ \ U, (outsideCross U j - 2)) +
    (if rootVertex ∈ S then 0 else O.card - 2) ≤ L.excess (oldVertex x) S at hE
  have hRootE : (if r then 0 else O.card - 2) ≤ L.excess (oldVertex x) S := by
    simpa only [r, decide_eq_true_eq] using ((Nat.le_add_left _ _).trans hE)
  have hExtra : mix = false → 3 ≤ U.card →
      (if special then (U.card - 2) + 2 * (U.card - 3) else 3 * (U.card - 2)) +
        (if r then 0 else O.card - 2) ≤ L.excess (oldVertex x) S := by
    intro hNm hLarge
    have hNoU : U ≠ {0, 5, 6} := of_decide_eq_false hNm
    have hBound := outside_excess_table U hIndU hNoU hLarge
    simpa only [r, special, decide_eq_true_eq] using (Nat.add_le_add_right hBound _).trans hE
  have hGrade : (∑ v ∈ S, L.grade v) ≤ 10 * S.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := S) (fun v _ => bounds.grade v) :
        (∑ v ∈ S, L.grade v) ≤ ∑ _ ∈ S, 10)
  have hGradeNoRoot : r = false → (∑ v ∈ S, L.grade v) ≤ 9 * S.card + 3 := by
    intro hr
    have hNRoot : rootVertex ∉ S := of_decide_eq_false hr
    simpa only [hNRoot, if_false, Nat.add_zero] using
      grade_sum_limit bounds hG.oldWidth S 3 (kind_hot_bound hG U hKind)
  have hTight : U.card = 3 → special = true →
      (∑ v ∈ S, L.grade v) ≤ 9 * S.card + (if r then 1 else 0) + 2 := by
    intro hg hs
    have h0 : (0 : Outside) ∈ U := of_decide_eq_true hs
    simpa only [r, decide_eq_true_eq] using
      grade_sum_limit bounds hG.oldWidth S 2 (kind_hot_at_zero hG U hKind hg h0)
  have hSmall : mix = true → r = false → S.card = 7 →
      (∑ v ∈ S, L.grade v) ≤ 9 * S.card + 1 := by
    intro hMix hR hWidth
    have hU : U = {0, 5, 6} := of_decide_eq_true hMix
    have hUS : U.card = 3 := by rw [hU]; decide
    rw [hR, if_neg (by decide : false ≠ true), Nat.zero_add] at hCount
    have hOC : O.card = 4 := by omega
    have hAll : insert x O = univ := (insert x O).eq_univ_of_card (by
      rw [card_insert_of_notMem hxO, hOC]
      decide)
    have hHotSub : gradeTenColumns rows U ⊆ rows x := by
      intro j hj
      obtain ⟨hjU, hjHot⟩ := mem_filter.mp hj
      by_contra hNo
      have hAtt : attachments rows univ j = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hall : i ∈ insert x O := hAll.symm ▸ mem_univ i
        rcases mem_insert.mp hall with rfl | hiO
        · exact hNo (mem_filter.mp hi).2
        · exact hInd _ (mem_filter.mp hiO).2 _ (mem_filter.mp hjU).2
            ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)
      have hd : ∀ j ∈ ({0, 5, 6} : Finset Outside), outsideDegree j ≤ 4 := by decide +kernel
      have hDeg := hd j (hU ▸ hjU)
      rw [degree_outside, hAtt, Nat.add_zero] at hjHot
      omega
    have hNRoot : rootVertex ∉ S := of_decide_eq_false hR
    simpa only [hNRoot, if_false, Nat.add_zero] using
      grade_sum_limit bounds hG.oldWidth S 1 ((card_le_card hHotSub).trans hSingle.le)
  obtain ⟨hm, hr, hmixed, hw, hex, hg⟩ := singleton_center_numeric
    m S.card p O.card U.card (L.excess (oldVertex x) S) (∑ v ∈ S, L.grade v)
    r mix special h.moves hPBound h.width hCount hOld hDisjoint hOut hMix hRootE hExtra hGrade
    hGradeNoRoot hTight hSmall h.raw
  exact ⟨hm, of_decide_eq_true hr, of_decide_eq_true hmixed, hw, hex, hg⟩

/-- A singly attached old vertex whose outside mate is regular has at most
six spokes once the geometric grade-cap constraints have been projected. -/
theorem regular_singleton_cap {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {x : Old} {j : Outside}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hG : SingletonGeometry rows) (hSingle : rows x = {j}) (hj : j ∈ regular) :
    spokes (oldVertex x) ≤ 6 := by
  let L := degreeSixLabel outside rows spokes
  have hOne : (rows x).card = 1 := by rw [hSingle, card_singleton]
  have hd : (L.neighbors (oldVertex x)).card = 2 := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x)).card = 2
    rw [degreeSixLabel_neighbors, degree_old, hOne]
  by_contra! h7
  have hCap := bounds.zeroMark (oldVertex x)
  have h9 : L.grade (oldVertex x) = 9 := by
    change (L.neighbors (oldVertex x)).card + spokes (oldVertex x) = 9
    omega
  obtain ⟨S', m, _, _, _, hCandidate⟩ :=
    degreeSix_exists_terminal h (oldVertex x) h9 hd (fun i => (bounds.zeroMark i).trans (by decide))
  let S := highLabels e S'
  obtain ⟨hm, hRoot, hU, hw, _, _⟩ := singleton_terminal_is_mixed bounds hG hOne hCandidate
  have hJ : j ∉ ({0, 5, 6} : Finset Outside) := by
    have h : ∀ j ∈ regular, j ∉ ({0, 5, 6} : Finset Outside) := by decide +kernel
    exact h j hj
  have hP : L.crossings (oldVertex x) S = 1 := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x) ∩ S).card = _
    rw [degreeSixLabel_neighbors, inter_comm, cross_old, if_pos hRoot, hSingle, hU]
    simp [hJ]
  have hWidth := hCandidate.width
  change S.card ≤ L.crossings (oldVertex x) S + 2 * m at hWidth
  rw [hP, hm] at hWidth
  change S.card ≤ 3 at hWidth
  have hFour : S.card = 4 := hw
  rw [hFour] at hWidth
  exact (Nat.not_succ_le_self 3) hWidth

end Erdos151.Order67.RootCoverageGroup398
