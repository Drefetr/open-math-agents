import Order67RootCoverageGroup106Ambient

/-! Raw rank of a grade-nine old singleton when outside zero is cold. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade degreeSixLabel_neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  sum_selected old_part_card attachments B A regular B_card A_card regular_card disjoint_sides)

private theorem toNat_if (b : Bool) : b.toNat = (if b = true then 1 else 0) := by cases b <;> rfl

private theorem singleton_cold_numeric (m p w o u g E : Nat) (r z : Bool)
    (hm : m ≤ 3) (hp : p ≤ r.toNat + 1) (hw : w ≤ p + 2 * m)
    (hParts : w = r.toNat + o + u) (ho : o ≤ 4) (ho0 : r = true → o = 0) (hu : u ≤ 5)
    (hE : 3 * (u - z.toNat - 2) ≤ E) (hG : g ≤ 10 * w)
    (hzG : z = true → g + 2 ≤ 10 * w)
    (hCold : r = false → g + z.toNat ≤ 9 * w + 3)
    (hFour : r = false → o = 4 → g + z.toNat ≤ 9 * w + 2)
    (hRaw : degreeSixFloor m + (9 - m - 2) + E ≤ 5 * (9 + m - w) + g) :
    m = 3 ∧ p = 1 ∧ w = 7 ∧ r = false ∧ z = true ∧ u = 3 ∧ o = 4 := by
  have hM : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hM with rfl | rfl | rfl | rfl
  · cases r <;> simp [degreeSixFloor] at * <;> omega
  · simp only [degreeSixFloor] at hRaw
    cases r
    · simp at hp
      omega
    · have hNo := ho0 rfl
      simp at hp hParts
      cases z
      · simp at hE
        omega
      · have hZ := hzG rfl
        omega
  · simp only [degreeSixFloor] at hRaw
    cases r
    · have hNum := hCold rfl
      simp at hp
      omega
    · have hNo := ho0 rfl
      simp at hp hParts
      cases z
      · simp at hE
        omega
      · have hZ := hzG rfl
        simp at hE
        omega
  · simp only [degreeSixFloor] at hRaw
    cases r
    · have hNum := hCold rfl
      simp at hp hParts
      have hW : w = 7 := by omega
      have hU : 3 ≤ u := by omega
      cases z
      · simp at hE
        by_cases hEq : u = 3
        · have hNum2 := hFour rfl (by omega)
          omega
        · omega
      · simp at hE hNum
        exact ⟨rfl, by omega, hW, rfl, rfl, by omega, by omega⟩
    · have hNo := ho0 rfl
      simp at hParts
      cases z <;> simp at hE <;> omega

def highTens (L : DegreeSixLabel) (S : Finset Vertex) : Finset Vertex := S.filter fun v => L.grade v = 10

theorem highTens_count (L : DegreeSixLabel) (S : Finset Vertex) (hRoot : rootVertex ∉ S) :
    (highTens L S).card = ((oldSelected S).filter fun i => L.grade (oldVertex i) = 10).card +
      ((outsideSelected S).filter fun j => L.grade (outsideVertex j) = 10).card := by
  let f := fun v : Vertex => if L.grade v = 10 then (1 : Nat) else 0
  have hSplit := sum_selected S f
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  simpa only [f, highTens, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one] using hSplit

theorem grade_sum_tens {L : DegreeSixLabel} (hB : ∀ v, L.grade v ≤ 10) (S : Finset Vertex) :
    (∑ v ∈ S, L.grade v) ≤ 9 * S.card + (highTens L S).card := by
  have hp (v : Vertex) : L.grade v ≤ 9 + if L.grade v = 10 then 1 else 0 := by
    have := hB v
    split <;> omega
  have := sum_le_sum (s := S) fun v _ => hp v
  simpa only [sum_add_distrib, ← sum_filter, highTens, sum_const, smul_eq_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using this

structure ColdZeroProfile (rows : Rows) (spokes : Vertex → Nat) : Prop where
  zeroGrade : (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 8
  oldTens : (univ.filter fun i : Old => (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10).card ≤ 1
  rowTens : ∀ S : Finset Vertex, rootVertex ∉ S →
    (∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) →
      (highTens (degreeSixLabel outside rows spokes) S).card ≤ 3

theorem selected_attachment_upper {rows : Rows} {S : Finset Vertex}
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j)
    {a : Outside} (ha : a ∈ outsideSelected S) : attachments rows univ a ≤ 5 - (oldSelected S).card := by
  rw [← old_part_card]
  apply card_le_card
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
    hI _ (mem_filter.mp h).2 _ (mem_filter.mp ha).2 ((adj_old_outside rows i a).mpr (mem_filter.mp hi).2)⟩

theorem outside_high_excess {rows : Rows} {spokes : Vertex → Nat} (x : Old) (S : Finset Vertex)
    (hSide : outsideSelected S ⊆ B ∨ outsideSelected S ⊆ insert 0 A) :
    3 * (((outsideSelected S).erase 0).card - 2) ≤
      (degreeSixLabel outside rows spokes).excess (oldVertex x) S := by
  let U := outsideSelected S
  let L := degreeSixLabel outside rows spokes
  let D := (univ \ S).erase (oldVertex x)
  let p := fun v => (S ∩ neighbors outside rows v).card - 2
  let V : Outside ↪ Vertex := ⟨outsideVertex, fun _ _ h => Sum.inr.inj (Option.some.inj
    ((rootMaskLabelEquiv 5 8).symm.injective h))⟩
  have hE : L.excess (oldVertex x) S = ∑ v ∈ D, p v := by
    simp only [L, DegreeSixLabel.excess, DegreeSixLabel.crossings, degreeSixLabel_neighbors, D, p, inter_comm]
  have hPrice (C : Finset Outside) (hN : Disjoint C U) (hCross : ∀ j ∈ C, (U.erase 0).card ≤ outsideCross U j) :
      C.card * ((U.erase 0).card - 2) ≤ L.excess (oldVertex x) S := by
    have hSub : C.map V ⊆ D := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
      have hjU := Finset.disjoint_left.mp hN hj
      have hNe : V j ≠ oldVertex x := by
        intro he
        have heq : (some (.inr j) : RootMaskVertex Old Outside) = some (.inl x) :=
          (rootMaskLabelEquiv 5 8).symm.injective he
        cases heq
      exact mem_erase.mpr ⟨hNe, mem_sdiff.mpr ⟨mem_univ _, fun hs => hjU (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩⟩
    rw [hE]
    calc
      _ = ∑ _ ∈ C, ((U.erase 0).card - 2) := by simp
      _ ≤ ∑ j ∈ C, p (V j) := by
        apply sum_le_sum
        intro j hj
        have hc := hCross j hj
        change _ ≤ (S ∩ neighbors outside rows (outsideVertex j)).card - 2
        rw [cross_outside]
        change _ ≤ outsideCross U j + attachments rows (oldSelected S) j - 2
        omega
      _ = ∑ v ∈ C.map V, p v := by rw [sum_map]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  change U ⊆ B ∨ U ⊆ insert 0 A at hSide
  change 3 * ((U.erase 0).card - 2) ≤ L.excess (oldVertex x) S
  rcases hSide with hB | hA
  · have hC : Disjoint A U := disjoint_sides.symm.mono_right hB
    have hCross (j : Outside) (hj : j ∈ A) : (U.erase 0).card ≤ outsideCross U j := by
      have hN : ∀ j ∈ A, outsideNeighbors j = regular := by decide +kernel
      rw [outsideCross, hN j hj]
      exact card_le_card fun k hk => mem_inter.mpr ⟨mem_of_mem_erase hk,
        mem_erase.mpr ⟨(mem_erase.mp hk).1, hB (mem_of_mem_erase hk)⟩⟩
    simpa only [A_card] using hPrice A hC hCross
  · have hC : Disjoint regular U := by
      apply Finset.disjoint_left.mpr
      intro j hj hu
      exact (mem_insert.mp (hA hu)).elim (mem_erase.mp hj).1
        (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hj))
    have hCross (j : Outside) (hj : j ∈ regular) : (U.erase 0).card ≤ outsideCross U j := by
      have hN : ∀ j ∈ regular, outsideNeighbors j = A := by decide +kernel
      rw [outsideCross, hN j hj]
      exact card_le_card fun k hk => mem_inter.mpr ⟨mem_of_mem_erase hk,
        (mem_insert.mp (hA (mem_of_mem_erase hk))).resolve_left (mem_erase.mp hk).1⟩
    have hP := hPrice regular hC hCross
    rw [regular_card] at hP
    omega

theorem grade_le_of_degree_four {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    (v : Vertex) (hDeg : (neighbors outside rows v).card ≤ 4) :
    (degreeSixLabel outside rows spokes).grade v ≤ 9 := by
  have hB := bounds.grade v
  by_contra! h9
  have h10 : (degreeSixLabel outside rows spokes).grade v = 10 := by omega
  have hc := bounds.noTD v h10
  rw [degreeSixLabel_grade] at h10
  omega

theorem singleton_many_old_tens {rows : Rows} {spokes : Vertex → Nat}
    (bounds : Bounds outside rows spokes)
    (hRare : (univ.filter fun i : Old => (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10).card ≤ 1)
    {x : Old} {S : Finset Vertex}
    (hx : oldVertex x ∉ S) (hRoot : rootVertex ∉ S) (hx1 : (rows x).card = 1) (hFour : (oldSelected S).card = 4)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    (highTens (degreeSixLabel outside rows spokes) S).card ≤ 2 := by
  let L := degreeSixLabel outside rows spokes
  let f := fun v : Vertex => if L.grade v = 10 then (1 : Nat) else 0
  have hO : oldSelected S = univ.erase x := by
    apply eq_of_subset_of_card_le
    · exact fun v hv => mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hv).2), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hFour]
  have hOutside (j : Outside) (hj : j ∈ outsideSelected S) (h10 : L.grade (outsideVertex j) = 10) : j ∈ rows x := by
    have hDeg : 5 ≤ (neighbors outside rows (outsideVertex j)).card := by
      by_contra! hn
      have hb := grade_le_of_degree_four bounds (outsideVertex j) (by omega)
      change L.grade (outsideVertex j) ≤ 9 at hb
      omega
    have hBase (j : Outside) : outsideDegree j ≤ 4 := (show ∀ j : Outside, outsideDegree j ≤ 4 by decide +kernel) j
    rw [degree_outside] at hDeg
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < attachments rows univ j by have := hBase j; omega)
    have hi' := (mem_filter.mp hi).2
    have hMiss : i ∉ oldSelected S := fun ho =>
      hInd _ (mem_filter.mp ho).2 _ (mem_filter.mp hj).2 ((adj_old_outside rows i j).mpr hi')
    rw [hO] at hMiss
    have he : i = x := by simpa using hMiss
    exact he ▸ hi'
  have hSplit := sum_selected S f
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  simp only [f, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one] at hSplit
  have hOld : ((oldSelected S).filter fun i => L.grade (oldVertex i) = 10).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans hRare
  have hOut : ((outsideSelected S).filter fun j => L.grade (outsideVertex j) = 10).card ≤ 1 :=
    (card_le_card fun j hj => hOutside j (mem_filter.mp hj).1 (mem_filter.mp hj).2).trans hx1.le
  change (highTens L S).card ≤ 2
  change (highTens L S).card = _ at hSplit
  omega

theorem cold_singleton_rank {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hP : ColdZeroProfile rows spokes) (hx1 : (rows x).card = 1) (hx7 : spokes (oldVertex x) = 7) :
    ∃ S : Finset Vertex,
      oldVertex x ∉ S ∧ rootVertex ∉ S ∧ (0 : Outside) ∈ outsideSelected S ∧
      (outsideSelected S).card = 3 ∧ (oldSelected S).card = 4 ∧ rows x ⊆ outsideSelected S ∧
      (∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) ∧
      63 ≤ ∑ v ∈ S, (degreeSixLabel outside rows spokes).grade v := by
  let L := degreeSixLabel outside rows spokes
  have hDeg : (L.neighbors (oldVertex x)).card = 2 := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x)).card = _
    rw [degreeSixLabel_neighbors, degree_old, hx1]
  have hGrade : L.grade (oldVertex x) = 9 := by
    change (L.neighbors (oldVertex x)).card + spokes (oldVertex x) = 9
    rw [hDeg, hx7]
  obtain ⟨I, m, _, _, _, hCand⟩ := degreeSix_exists_terminal h (oldVertex x) hGrade hDeg
    (fun v => (bounds.zeroMark v).trans (by decide))
  let S := highLabels emb I
  let O := oldSelected S
  let U := outsideSelected S
  let r := decide (rootVertex ∈ S)
  let z := decide ((0 : Outside) ∈ U)
  let p := L.crossings (oldVertex x) S
  let g := ∑ v ∈ S, L.grade v
  let E := L.excess (oldVertex x) S
  have hx : oldVertex x ∉ S := hCand.center_omitted
  have hI (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun ha => hCand.independent i hi j hj (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, ha⟩)
  have hIU (i : Outside) (hi : i ∈ U) (j : Outside) (hj : j ∈ U) : ¬ outside.Adj i j :=
    fun ha => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hSide := outsideSupportKind U hIU
  have hU5 : U.card ≤ 5 := hSide.elim (fun hB => (card_le_card hB).trans B_card.le)
    (fun hA => (card_le_card hA).trans (by decide))
  have hO4 : O.card ≤ 4 := by
    have hSub : O ⊆ univ.erase x := fun i hi => mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hi).2), mem_univ _⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hCard
    exact hCard
  have hO0 : r = true → O.card = 0 := by
    intro hr
    have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hI _ (of_decide_eq_true hr) _ (mem_filter.mp hi).2 (adj_root_old rows i)
    simp [hEmpty]
  have hPval : p = r.toNat + (rows x ∩ U).card := by
    change ((degreeSixLabel outside rows spokes).neighbors (oldVertex x) ∩ S).card = _
    rw [degreeSixLabel_neighbors, inter_comm, cross_old]
    simp [r, toNat_if, U]
  have hPmax : p ≤ r.toNat + 1 := by
    rw [hPval]
    exact Nat.add_le_add_left ((card_le_card inter_subset_left).trans hx1.le) _
  have hParts : S.card = r.toNat + O.card + U.card := by simpa [r, toNat_if, O, U] using selected_card S
  have he : 3 * (U.card - z.toNat - 2) ≤ E := by
    have hh := outside_high_excess (rows := rows) (spokes := spokes) x S hSide
    have hz : (U.erase 0).card = U.card - z.toNat := by by_cases hz : (0 : Outside) ∈ U <;> simp [z, hz, Bool.toNat]
    change 3 * ((U.erase 0).card - 2) ≤ E at hh
    rw [hz] at hh
    exact hh
  have hg : g ≤ 10 * S.card := by
    have hB (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
    simpa only [g, sum_const, smul_eq_mul, Nat.mul_comm] using sum_le_sum (s := S) (fun v _ => hB v)
  have hMem : z = true ↔ outsideVertex 0 ∈ S := by simp [z, U, outsideSelected]
  have hz : z = true → g + 2 ≤ 10 * S.card := by
    intro hz
    have hSum := sum_erase_add S L.grade (hMem.mp hz)
    have hLeft : (∑ v ∈ S.erase (outsideVertex 0), L.grade v) ≤ 10 * (S.card - 1) := by
      have hB (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
      simpa only [sum_const, smul_eq_mul, Nat.mul_comm, card_erase_of_mem (hMem.mp hz)] using
        sum_le_sum (s := S.erase (outsideVertex 0)) (fun v _ => hB v)
    have hZero : L.grade (outsideVertex 0) ≤ 8 := hP.zeroGrade
    change _ + L.grade (outsideVertex 0) = g at hSum
    have hs := card_pos.mpr ⟨_, hMem.mp hz⟩
    omega
  have hs : g + z.toNat ≤ 9 * S.card + (highTens L S).card := by
    have hPoint (v : Vertex) : L.grade v + (decide (v = outsideVertex 0)).toNat ≤
        9 + (decide (L.grade v = 10)).toNat := by
      have hB : L.grade v ≤ 10 := bounds.grade v
      by_cases h0 : v = outsideVertex 0
      · subst v
        have hC : L.grade (outsideVertex 0) ≤ 8 := hP.zeroGrade
        simp only [decide_true, Bool.toNat_true]
        omega
      · simp only [decide_eq_false h0, Bool.toNat_false, Nat.add_zero]
        by_cases h10 : L.grade v = 10 <;> simp [h10, Bool.toNat] <;> omega
    have hS := sum_le_sum (s := S) fun v _ => hPoint v
    simp only [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm] at hS
    have hZ : (∑ v ∈ S, (decide (v = outsideVertex 0)).toNat) = z.toNat := by
      simp only [toNat_if, decide_eq_true_eq]
      rw [sum_ite_eq']
      by_cases h0 : outsideVertex 0 ∈ S
      · simp [h0, hMem.mpr h0]
      · have hZ : z = false := decide_eq_false (fun hz : (0 : Outside) ∈ U => h0 (mem_filter.mp hz).2)
        simp [h0, hZ]
    have hT : (∑ v ∈ S, (decide (L.grade v = 10)).toNat) = (highTens L S).card := by
      simp only [toNat_if, decide_eq_true_eq, highTens, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
    rw [hZ, hT] at hS
    exact hS
  have hCold (hr : r = false) : g + z.toNat ≤ 9 * S.card + 3 :=
    hs.trans (Nat.add_le_add_left (hP.rowTens S (of_decide_eq_false hr) hI) _)
  have hFour (hr : r = false) (ho : O.card = 4) : g + z.toNat ≤ 9 * S.card + 2 :=
    hs.trans (Nat.add_le_add_left (singleton_many_old_tens bounds hP.oldTens hx (of_decide_eq_false hr) hx1 ho hI) _)
  obtain ⟨hm, hp, hw, hr, hZ, hU, hO⟩ := singleton_cold_numeric m p S.card O.card U.card g E r z
    hCand.moves hPmax hCand.width hParts hO4 hO0 hU5 he hg hz hCold hFour hCand.raw
  have hP1 : (rows x ∩ U).card = 1 := by rw [hr] at hPval; simpa [hp] using hPval.symm
  have hAll : rows x ∩ U = rows x := eq_of_subset_of_card_le inter_subset_left (by rw [hP1, hx1])
  have hg63 : 63 ≤ g := by
    have hBudget : degreeSixFloor m + (9 - m - 2) + E ≤ 5 * (9 + m - S.card) + g := hCand.raw
    rw [hm, hw] at hBudget
    simp only [degreeSixFloor] at hBudget
    omega
  exact ⟨S, hx, of_decide_eq_false hr, of_decide_eq_true hZ, hU, hO, hAll ▸ inter_subset_right, hI, hg63⟩

end Erdos151.Order67.RootCoverageGroup106
