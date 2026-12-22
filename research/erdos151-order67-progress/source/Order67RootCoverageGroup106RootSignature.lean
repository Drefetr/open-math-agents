import Order67RootCoverageGroup106Raw
import Order67RootCoverageGroup106Anchor

/-! A direct root obstruction for a narrow family of topology-106 layouts. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade degreeSixLabel_neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected
  selected_card sum_selected old_part_card attachments B A regular A_card regular_card disjoint_sides)

def touched (rows : Rows) (O : Finset Old) : Finset Outside :=
  regular.filter (fun j => 0 < attachments rows O j)

structure RootSignature (rows : Rows) : Prop where
  width : ∀ i, (rows i).card ≤ 3
  regularHit : ∀ i, (rows i ∩ regular).Nonempty
  noA : ∀ j ∈ A, attachments rows univ j = 0
  zeroTwo : attachments rows univ 0 = 2
  threeTouched : 3 ≤ (touched rows univ).card
  twoTouched : ∀ O : Finset Old, O.card = 3 → attachments rows O 0 = 0 → 2 ≤ (touched rows O).card

instance (rows : Rows) : Decidable (RootSignature rows) := decidable_of_iff
  ((∀ i, (rows i).card ≤ 3) ∧ (∀ i, (rows i ∩ regular).Nonempty) ∧
    (∀ j ∈ A, attachments rows univ j = 0) ∧ attachments rows univ 0 = 2 ∧
    3 ≤ (touched rows univ).card ∧
    (∀ O : Finset Old, O.card = 3 → attachments rows O 0 = 0 → 2 ≤ (touched rows O).card))
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩,
    fun h => ⟨h.width, h.regularHit, h.noA, h.zeroTwo, h.threeTouched, h.twoTouched⟩⟩

private theorem selected_att {rows : Rows} {S : Finset Vertex}
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j)
    {j : Outside} (hj : j ∈ outsideSelected S) : attachments rows univ j ≤ 5 - (oldSelected S).card := by
  rw [← old_part_card]
  apply card_le_card
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
    hI _ (mem_filter.mp h).2 _ (mem_filter.mp hj).2 ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)⟩

private theorem selected_disjoint_touched {rows : Rows} {S : Finset Vertex}
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    Disjoint (outsideSelected S) (touched rows (oldSelected S)) := by
  apply Finset.disjoint_left.mpr
  intro j hj ht
  obtain ⟨i, hi⟩ := card_pos.mp (mem_filter.mp ht).2
  exact hI _ (mem_filter.mp (mem_filter.mp hi).1).2 _ (mem_filter.mp hj).2
    ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)

private theorem subset_regular_nozero {U : Finset Outside} (hB : U ⊆ B) (h0 : (0 : Outside) ∉ U) : U ⊆ regular := by
  intro j hj
  refine mem_erase.mpr ⟨?_, hB hj⟩
  rintro rfl
  exact h0 hj

private theorem outside_cap_shape {rows : Rows} (h : RootSignature rows) (S : Finset Vertex)
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    let O := oldSelected S
    let U := outsideSelected S
    (4 ≤ O.card → U.card ≤ 3) ∧
      (O = univ → 2 ≤ U.card → U ⊆ A) ∧
      (O.card = 3 → 4 ≤ U.card → U ⊆ insert 0 A) := by
  let O := oldSelected S
  let U := outsideSelected S
  have hIU : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j :=
    fun i hi j hj ha => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hSide := outsideSupportKind U hIU
  have hZero : 4 ≤ O.card → (0 : Outside) ∉ U := by
    intro h4 hu
    have hs : attachments rows univ 0 ≤ 5 - O.card := selected_att hI hu
    have := h.zeroTwo
    omega
  have hTouch : (touched rows O).Nonempty ↔ O.Nonempty := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := card_pos.mp (mem_filter.mp hj).2
      exact ⟨i, (mem_filter.mp hi).1⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := h.regularHit i
      have hj' : 0 < attachments rows O j := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (mem_inter.mp hj).1⟩⟩
      exact ⟨j, mem_filter.mpr ⟨(mem_inter.mp hj).2, hj'⟩⟩
  have hDisj := selected_disjoint_touched hI
  have hPack (V : Finset Outside) (hV : V ⊆ regular) (hDis : Disjoint V (touched rows O)) :
      V.card + (touched rows O).card ≤ 4 := by
    rw [← card_union_of_disjoint hDis, ← regular_card]
    exact card_le_card (union_subset hV (filter_subset _ _))
  have hAOnly (hSide : U ⊆ insert (0 : Outside) A) (h0 : (0 : Outside) ∉ U) : U ⊆ A := by
    intro j hj
    exact (mem_insert.mp (hSide hj)).resolve_left (fun e => h0 (e ▸ hj))
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    change 4 ≤ O.card at h4
    change U.card ≤ 3
    rcases hSide with hB | hA
    · have hs := hPack U (subset_regular_nozero hB (hZero h4)) hDisj
      have hp := card_pos.mpr (hTouch.mpr (card_pos.mp (show 0 < O.card by omega)))
      omega
    · exact (card_le_card (hAOnly hA (hZero h4))).trans A_card.le
  · intro hAll hu
    change O = univ at hAll
    change 2 ≤ U.card at hu
    have h4 : 4 ≤ O.card := by rw [hAll, card_univ, Fintype.card_fin]; decide
    rcases hSide with hB | hA
    · have hp := hPack U (subset_regular_nozero hB (hZero h4)) hDisj
      have ht := h.threeTouched
      rw [← hAll] at ht
      omega
    · exact hAOnly hA (hZero h4)
  · intro hThree hu
    change O.card = 3 at hThree
    change 4 ≤ U.card at hu
    rcases hSide with hB | hA
    · exfalso
      by_cases h0 : (0 : Outside) ∈ U
      · have hA0 : attachments rows O 0 = 0 := by
          by_contra! hPos
          obtain ⟨i, hi⟩ := card_pos.mp (show 0 < attachments rows O 0 by omega)
          exact hI _ (mem_filter.mp (mem_filter.mp hi).1).2 _ (mem_filter.mp h0).2
            ((adj_old_outside rows i 0).mpr (mem_filter.mp hi).2)
        have hp := hPack (U.erase 0) (fun j hj => mem_erase.mpr
            ⟨(mem_erase.mp hj).1, hB (mem_erase.mp hj).2⟩) (hDisj.mono_left (erase_subset _ _))
        rw [card_erase_of_mem h0] at hp
        have ht := h.twoTouched O hThree hA0
        omega
      · have hs := hPack U (subset_regular_nozero hB h0) hDisj
        have hp := card_pos.mpr (hTouch.mpr (card_pos.mp (show 0 < O.card by omega)))
        omega
    · exact hA

private theorem A_root_excess {rows : Rows} {spokes : Vertex → Nat} (h : RootSignature rows) (S : Finset Vertex)
    (hOld : oldSelected S = univ) (hU : outsideSelected S ⊆ A) (hLarge : 2 ≤ (outsideSelected S).card) :
    3 ≤ (degreeSixLabel outside rows spokes).excess 13 S ∧
      ((outsideSelected S).card = 3 → 4 ≤ (degreeSixLabel outside rows spokes).excess 13 S) := by
  let U := outsideSelected S
  let D := (univ \ S).erase (13 : Vertex)
  let p := fun v => (S ∩ neighbors outside rows v).card - 2
  have hE : (degreeSixLabel outside rows spokes).excess 13 S = ∑ v ∈ D, p v := by
    simp only [DegreeSixLabel.excess, DegreeSixLabel.crossings, degreeSixLabel_neighbors, D, p, inter_comm]
  let R := regular.map ⟨outsideVertex, fun _ _ h => Sum.inr.inj (Option.some.inj
    ((rootMaskLabelEquiv 5 8).symm.injective h))⟩
  have hR : R ⊆ D := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hj
    have han : a ∉ U := fun hu => Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase ha) (hU hu)
    have hNe : outsideVertex a ≠ (13 : Vertex) := by
      intro he
      have hEq : (some (.inr a) : RootMaskVertex Old Outside) = none :=
        (rootMaskLabelEquiv 5 8).symm.injective (he.trans (show (13 : Vertex) = rootVertex by decide))
      cases hEq
    exact mem_erase.mpr ⟨hNe,
      mem_sdiff.mpr ⟨mem_univ _, fun hs => han (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩⟩
  have hCross (j : Outside) (hj : j ∈ regular) : p (outsideVertex j) =
      U.card + attachments rows univ j - 2 := by
    dsimp [p]
    rw [cross_outside, hOld]
    have hn : ∀ j ∈ regular, outsideNeighbors j = A := by decide +kernel
    rw [outsideCross, hn j hj, inter_eq_left.mpr hU]
  have hPrice : (∑ j ∈ regular, (U.card + attachments rows univ j - 2)) ≤
      (degreeSixLabel outside rows spokes).excess 13 S := by
    rw [hE]
    have hs := sum_le_sum_of_subset_of_nonneg (f := p) hR (fun _ _ _ => Nat.zero_le _)
    rw [sum_map] at hs
    exact (sum_congr rfl (fun j hj => (hCross j hj).symm)).le.trans hs
  have h3 : (touched rows univ).card ≤ ∑ j ∈ regular, (U.card + attachments rows univ j - 2) := by
    calc
      _ = ∑ _ ∈ touched rows univ, (1 : Nat) := by simp
      _ ≤ ∑ j ∈ touched rows univ, (U.card + attachments rows univ j - 2) := by
        apply sum_le_sum
        intro j hj
        have hPos := (mem_filter.mp hj).2
        change 0 < attachments rows univ j at hPos
        change 2 ≤ U.card at hLarge
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  refine ⟨h.threeTouched.trans (h3.trans hPrice), fun hu => ?_⟩
  have h4 : 4 ≤ ∑ j ∈ regular, (U.card + attachments rows univ j - 2) := by
    calc
      _ = ∑ j ∈ regular, (1 : Nat) := by simp [regular_card]
      _ ≤ _ := sum_le_sum fun j _ => by rw [hu]; omega
  exact h4.trans hPrice

theorem no_ambient_root_signature {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes))
    (bounds : Bounds outside rows spokes) (signature : RootSignature rows)
    (hRootGrade : (degreeSixLabel outside rows spokes).grade 13 = 10) : False := by
  let L := degreeSixLabel outside rows spokes
  have hSpokes (v : Vertex) : L.spokes v ≤ 8 := (bounds.zeroMark v).trans (by decide)
  obtain ⟨m, S, hm, hInd, hOut, hRet, hWidth, hRaw⟩ :=
    exists_labelled_local_raw_candidate (U := L) ambient rfl (fun _ => le_rfl) hSpokes (by decide) hRootGrade
  let O := oldSelected S
  let U := outsideSelected S
  let E := L.excess 13 S
  let g := ∑ v ∈ S, L.grade v
  let w := S.card
  have hRoot : rootVertex ∉ S := hOut
  have hW : w = O.card + U.card := by
    change S.card = O.card + U.card
    rw [selected_card, if_neg hRoot, Nat.zero_add]
  have hO : O.card ≤ 5 := by simpa using card_le_univ O
  have hp : L.crossings 13 S = O.card := by
    change ((degreeSixLabel outside rows spokes).neighbors rootVertex ∩ S).card = O.card
    rw [degreeSixLabel_neighbors, inter_comm, cross_root]
  have hRootDegree : (L.neighbors 13).card = 5 := by
    change ((degreeSixLabel outside rows spokes).neighbors rootVertex).card = 5
    rw [degreeSixLabel_neighbors]
    simpa [oldSelected] using cross_root rows (univ : Finset Vertex)
  rw [hp, hRootDegree] at hRet
  rw [hp] at hWidth
  change 5 ≤ O.card + m at hRet
  change m < 13 - 10 at hm
  change w ≤ O.card + 2 * m at hWidth
  change degreeSixFloor (10 + m - 9) + (10 - m - 2) + E ≤ 5 * (10 + m - w) + g at hRaw
  have hGeom (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun ha => hInd i hi j hj (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, ha⟩)
  have hShape := outside_cap_shape signature S hGeom
  change (4 ≤ O.card → U.card ≤ 3) ∧ (O = univ → 2 ≤ U.card → U ⊆ A) ∧
    (O.card = 3 → 4 ≤ U.card → U ⊆ insert 0 A) at hShape
  have hNine (v : Vertex) (hDeg : (neighbors outside rows v).card ≤ 4) : L.grade v ≤ 9 := by
    have hGrade : L.grade v ≤ 10 := bounds.grade v
    by_contra! h9
    have h10 : L.grade v = 10 := by omega
    have hC := bounds.noTD v h10
    change (degreeSixLabel outside rows spokes).grade v = 10 at h10
    rw [degreeSixLabel_grade] at h10
    omega
  have deg0 : (neighbors outside rows (outsideVertex 0)).card ≤ 4 := by
    rw [degree_outside, signature.zeroTwo, show outsideDegree 0 = 0 by decide +kernel]
    decide
  have degA (j : Outside) (hj : j ∈ A) : (neighbors outside rows (outsideVertex j)).card ≤ 4 := by
    rw [degree_outside, signature.noA j hj, Nat.add_zero, outsideDegree_eq]
    split <;> (try split) <;> decide
  have hOldNine (i : Old) : L.grade (oldVertex i) ≤ 9 := by
    apply hNine
    rw [degree_old]
    have := signature.width i
    omega
  have hOutsideNine (j : Outside) (hj : j ∈ insert 0 A) : L.grade (outsideVertex j) ≤ 9 := by
    rcases mem_insert.mp hj with rfl | ha
    · exact hNine _ deg0
    · exact hNine _ (degA j ha)
  have hSplit := sum_selected S L.grade
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  change g = (∑ i ∈ O, L.grade (oldVertex i)) + ∑ j ∈ U, L.grade (outsideVertex j) at hSplit
  have hOldSum : (∑ i ∈ O, L.grade (oldVertex i)) ≤ 9 * O.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := O) (fun i _ => hOldNine i)
  have hGeneral : g + O.card ≤ 10 * w := by
    have hu : (∑ j ∈ U, L.grade (outsideVertex j)) ≤ 10 * U.card := by
      have hcap (j : Outside) : L.grade (outsideVertex j) ≤ 10 := bounds.grade (outsideVertex j)
      simpa only [sum_const, smul_eq_mul, Nat.mul_comm] using sum_le_sum (s := U) (fun j _ => hcap j)
    omega
  have hOfNine (hU : ∀ j ∈ U, L.grade (outsideVertex j) ≤ 9) : g ≤ 9 * w := by
    have hu : (∑ j ∈ U, L.grade (outsideVertex j)) ≤ 9 * U.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := U) hU
    omega
  have hHeavy (h4 : 4 ≤ O.card) : g ≤ 9 * w := by
    apply hOfNine
    intro j hj
    by_cases hr : j ∈ regular
    · have ha : attachments rows univ j ≤ 5 - O.card := selected_att hGeom hj
      have hj0 : j ≠ 0 := (mem_erase.mp hr).1
      apply hNine
      rw [degree_outside, outsideDegree_eq, if_neg hj0, if_pos hr]
      omega
    · apply hOutsideNine
      have hSplit' : ∀ j : Outside, j ∈ regular ∨ j ∈ insert 0 A := by decide +kernel
      exact (hSplit' j).resolve_left hr
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · have h9 := hHeavy (by omega)
    simp [degreeSixFloor] at hRaw
    omega
  · have h9 := hHeavy (by omega)
    simp [degreeSixFloor] at hRaw
    have hSeven : w = 7 := by omega
    have hAll : O = univ := O.eq_univ_of_card (by simpa using (show O.card = 5 by omega))
    have hTwo : 2 ≤ U.card := by omega
    have hu := hShape.2.1 hAll hTwo
    have he : 3 ≤ E := (A_root_excess (spokes := spokes) signature S hAll hu hTwo).1
    omega
  · simp [degreeSixFloor] at hRaw
    by_cases h4 : 4 ≤ O.card
    · have h9 := hHeavy h4
      have hu := hShape.1 h4
      have hAll : O = univ := O.eq_univ_of_card (by simpa using (show O.card = 5 by omega))
      have hU3 : U.card = 3 := by omega
      have hTwo : 2 ≤ U.card := by omega
      have hA := hShape.2.1 hAll hTwo
      have he : 4 ≤ E := (A_root_excess (spokes := spokes) signature S hAll hA hTwo).2 hU3
      omega
    · have h3 : O.card = 3 := by omega
      have hU := hShape.2.2 h3 (by omega)
      have h9 := hOfNine fun j hj => hOutsideNine j (hU hj)
      omega

end Erdos151.Order67.RootCoverageGroup106
