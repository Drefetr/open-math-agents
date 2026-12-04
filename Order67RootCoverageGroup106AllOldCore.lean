import Order67RootCoverageGroup106BProfile
import Order67RootCoverageGroup106WarmRank

/-! Grades and attachments once the global XII chooses all five old highs. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  attachments attachment_cut B A regular A_card old_part_card disjoint_sides)

theorem degree_five_of_ten {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    (v : Vertex) (hTen : (degreeSixLabel outside rows spokes).grade v = 10) :
    (neighbors outside rows v).card = 5 := by
  have hd := bounds.degree v
  have hs := bounds.noTD v hTen
  rw [degreeSixLabel_grade] at hTen
  omega

theorem chosen_column_empty {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hAll : oldSelected S = univ) {j : Outside} (hj : j ∈ outsideSelected S) :
    attachments rows univ j = 0 := by
  have hh := selected_attachment_upper h.independent hj
  rw [hAll, card_univ, Fintype.card_fin] at hh
  omega

theorem all_old_row_side {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hAll : oldSelected S = univ) (i : Old) :
    rows i ⊆ insert 0 (leftRegular S) ∨ rows i ⊆ insert 0 A := by
  have hio : i ∈ oldSelected S := by rw [hAll]; exact mem_univ _
  have hMiss := chosen_old_misses h hio
  apply (outsideSupportKind (rows i) (h.independentRows i)).imp_left
  intro hb j hj
  by_cases h0 : j = 0
  · exact mem_insert.mpr (Or.inl h0)
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h0, hb hj⟩, Finset.disjoint_left.mp hMiss hj⟩)

theorem outside_zero_grade {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes) :
    (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ attachments rows univ 0 + 7 := by
  rw [degreeSixLabel_grade, degree_outside, show outsideDegree 0 = 0 by decide +kernel, Nat.zero_add]
  exact Nat.add_le_add_left (bounds.zeroMark _) _

theorem outside_ten_attached {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    {j : Outside} (hTen : (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10) :
    0 < attachments rows univ j := by
  have hd := degree_five_of_ten bounds (outsideVertex j) hTen
  rw [degree_outside] at hd
  have ha := (show ∀ j : Outside, outsideDegree j ≤ 4 by decide +kernel) j
  omega

theorem outside_hot_mate {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    {x : Old} {S : Finset Vertex} (hx : oldVertex x ∉ S) (hO : (oldSelected S).card = 4)
    (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) {j : Outside}
    (hj : j ∈ outsideSelected S) (hjTen : (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10) :
    j ∈ rows x := by
  have hEq : oldSelected S = univ.erase x := by
    apply eq_of_subset_of_card_le
    · exact fun k hk => mem_erase.mpr ⟨fun he => hx (he ▸ (mem_filter.mp hk).2), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hO]
  obtain ⟨i, hi⟩ := card_pos.mp (outside_ten_attached bounds hjTen)
  have hNo : i ∉ oldSelected S := fun ho =>
    hI _ (mem_filter.mp ho).2 _ (mem_filter.mp hj).2 ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)
  rw [hEq] at hNo
  have he : i = x := by simpa using hNo
  exact he ▸ (mem_filter.mp hi).2

theorem all_old_deficit_two {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) : oldDef (oldSelected S) d ≤ 2 := by
  have hb := B_price_bound h
  have hMin := h.twoRegular
  change 2 ≤ (chosenRegular S).card at hMin
  omega

theorem all_old_ten_count {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (bounds : Bounds outside rows spokes) (h : GlobalSupport rows S (fun v => 7 - spokes v))
    (hAll : oldSelected S = univ) :
    (univ.filter fun i : Old => (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10).card ≤ 1 := by
  let T := univ.filter fun i : Old => (degreeSixLabel outside rows spokes).grade (oldVertex i) = 10
  let d := fun v => 7 - spokes v
  have hBound := all_old_deficit_two h
  rw [hAll] at hBound
  have hTen : 2 * T.card ≤ oldDef univ d := by
    calc
      _ = ∑ _ ∈ T, (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ T, d (oldVertex j) := by
        apply sum_le_sum
        intro i hi
        have hs := bounds.noTD (oldVertex i) (mem_filter.mp hi).2
        change 2 ≤ 7 - spokes (oldVertex i)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  change T.card ≤ 1
  change oldDef univ d ≤ 2 at hBound
  omega

theorem all_old_regular_tens_le_two {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex} {d : Vertex → Nat}
    (bounds : Bounds outside rows spokes) (h : GlobalSupport rows S d) (hAll : oldSelected S = univ)
    (Y : Finset Outside) (hR : Y ⊆ regular)
    (hTen : ∀ j ∈ Y, (degreeSixLabel outside rows spokes).grade (outsideVertex j) = 10) : Y.card ≤ 2 := by
  have hSub : Y ⊆ leftRegular S := fun j hj => mem_sdiff.mpr ⟨hR hj, fun hu => by
    have hA := chosen_column_empty h hAll hu
    have hPos := outside_ten_attached bounds (hTen j hj)
    omega⟩
  have hY := card_le_card hSub
  have hB := regular_left_count S
  have hQ := h.twoRegular
  change 2 ≤ (chosenRegular S).card at hQ
  omega

theorem all_old_width_four_hits_A_zero {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hAll : oldSelected S = univ) {i : Old} (hi : (rows i).card = 4) :
    rows i = insert 0 A := by
  have hBal := regular_left_count S
  have hMin := h.twoRegular
  change 2 ≤ (chosenRegular S).card at hMin
  rcases all_old_row_side h hAll i with hB | hA
  · have hCard := card_le_card hB
    have hh : (insert (0 : Outside) (leftRegular S)).card = (leftRegular S).card + 1 :=
      card_insert_of_notMem fun hj => (mem_erase.mp (mem_sdiff.mp hj).1).1 rfl
    rw [hh] at hCard
    omega
  · exact eq_of_subset_of_card_le hA (by rw [hi]; decide +kernel)

theorem all_old_warm_profile {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (bounds : Bounds outside rows spokes) (h : GlobalSupport rows S (fun v => 7 - spokes v))
    (hAll : oldSelected S = univ) (h0 : attachments rows univ 0 ≤ 4) : WarmZeroProfile rows spokes := by
  let L := degreeSixLabel outside rows spokes
  have hG0 : L.grade (outsideVertex 0) ≤ 9 := by
    apply grade_le_of_degree_four bounds
    rw [degree_outside, show outsideDegree 0 = 0 by decide +kernel, Nat.zero_add]
    exact h0
  have hRare := all_old_ten_count bounds h hAll
  refine ⟨hG0, hRare, ?_⟩
  intro V hRoot hI
  let O := oldSelected V
  let U := outsideSelected V
  let R := O.filter fun i => L.grade (oldVertex i) = 10
  let T := U.filter fun j => L.grade (outsideVertex j) = 10
  have hCount := highTens_count L V hRoot
  change (highTens L V).card = R.card + T.card at hCount
  have hR : R.card ≤ 1 := (card_le_card (filter_subset_filter _ (subset_univ O))).trans hRare
  have hT0 : (0 : Outside) ∉ T := by intro hj; have h10 := (mem_filter.mp hj).2; omega
  have hSide := outsideSupportKind U (fun i hi j hj ha => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
    ((adj_outside_outside rows i j).mpr ha))
  rw [hCount]
  rcases hSide with hB | hA
  · have hReg : T ⊆ regular := fun j hj => mem_erase.mpr ⟨fun he => hT0 (he ▸ hj), hB (mem_filter.mp hj).1⟩
    have hTwo := all_old_regular_tens_le_two bounds h hAll T hReg (fun j hj => (mem_filter.mp hj).2)
    omega
  · have hTA : T ⊆ A := fun j hj => (mem_insert.mp (hA (mem_filter.mp hj).1)).resolve_left (fun he => hT0 (he ▸ hj))
    have hT3 := (card_le_card hTA).trans A_card.le
    by_cases he : R.card = 0
    · omega
    · obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      have hw := degree_five_of_ten bounds (oldVertex i) (mem_filter.mp hi).2
      rw [degree_old] at hw
      have hRow := all_old_width_four_hits_A_zero h hAll (show (rows i).card = 4 by omega)
      have hT : T = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
        hI _ (mem_filter.mp (mem_filter.mp hi).1).2 _ (mem_filter.mp (mem_filter.mp hj).1).2
          ((adj_old_outside rows i j).mpr (by rw [hRow]; exact mem_insert_of_mem (hTA hj)))
      rw [hT, card_empty]
      omega

theorem all_old_cold_singleton_drop {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex} {x : Old}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hAll : oldSelected S = univ)
    (h0 : attachments rows univ 0 ≤ 1)
    (hNoOldTen : ∀ i, (degreeSixLabel outside rows spokes).grade (oldVertex i) ≤ 9)
    (hx : (rows x).card = 1) : spokes (oldVertex x) ≤ 6 := by
  let L := degreeSixLabel outside rows spokes
  have hZero := outside_zero_grade bounds
  change L.grade (outsideVertex 0) ≤ attachments rows univ 0 + 7 at hZero
  have hG0 : L.grade (outsideVertex 0) ≤ 8 := by omega
  have hWarm := all_old_warm_profile bounds h hAll (h0.trans (by decide))
  have hCold : ColdZeroProfile rows spokes := ⟨hG0, hWarm.oldTens, hWarm.rowTens⟩
  by_contra! hn
  have hX7 : spokes (oldVertex x) = 7 := by have := bounds.zeroMark (oldVertex x); omega
  obtain ⟨V, hxV, hRoot, hz, hUC, hOC, _, hI, hG⟩ := cold_singleton_rank ambient bounds hCold hx hX7
  have hV7 : V.card = 7 := by
    have hh := selected_card V
    rw [if_neg hRoot, Nat.zero_add, hUC, hOC] at hh
    exact hh
  have hzV := (mem_filter.mp hz).2
  let T := (outsideSelected V).filter fun j => L.grade (outsideVertex j) = 10
  have hCount := highTens_count L V hRoot
  have hOldZero : ((oldSelected V).filter fun i => L.grade (oldVertex i) = 10) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i hi => by
      have hg := (mem_filter.mp hi).2
      have h9 : L.grade (oldVertex i) ≤ 9 := hNoOldTen i
      omega
  rw [hOldZero, card_empty, Nat.zero_add] at hCount
  change (highTens L V).card = T.card at hCount
  have hSum := sum_erase_add V L.grade hzV
  have hCap (v : Vertex) : L.grade v ≤ 10 := bounds.grade v
  have hSum9 := grade_sum_tens hCap (V.erase (outsideVertex 0))
  rw [card_erase_of_mem hzV, hV7] at hSum9
  have hTsmall : (highTens L (V.erase (outsideVertex 0))).card ≤ T.card := by
    rw [← hCount]
    exact card_le_card (filter_subset_filter _ (erase_subset _ _))
  change 63 ≤ ∑ v ∈ V, L.grade v at hG
  by_cases hEmpty : attachments rows univ 0 = 0
  · have hZero7 : L.grade (outsideVertex 0) ≤ 7 := by omega
    have hT1 : T.card ≤ 1 := (card_le_card fun j hj => outside_hot_mate bounds hxV hOC hI
      (mem_filter.mp hj).1 (mem_filter.mp hj).2).trans hx.le
    omega
  · have hPos : 0 < attachments rows univ 0 := by omega
    obtain ⟨i, hi⟩ := card_pos.mp hPos
    have hr : (0 : Outside) ∈ rows i := (mem_filter.mp hi).2
    have hSub : oldSelected V ⊆ univ.erase x := fun j hj => mem_erase.mpr
      ⟨fun he => hxV (he ▸ (mem_filter.mp hj).2), mem_univ _⟩
    have hOeq : oldSelected V = univ.erase x := eq_of_subset_of_card_le hSub (by
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hOC])
    have hiNo : i ∉ oldSelected V := fun hn => hI _ (mem_filter.mp hn).2 _ hzV ((adj_old_outside rows i 0).mpr hr)
    rw [hOeq] at hiNo
    have he : i = x := by simpa using hiNo
    have hx0 : (0 : Outside) ∈ rows x := he ▸ hr
    have hxOnly : rows x = {0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx0) (by rw [card_singleton, hx])).symm
    have hT0 : T = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have hm := outside_hot_mate bounds hxV hOC hI (mem_filter.mp hj).1 (mem_filter.mp hj).2
      rw [hxOnly, mem_singleton] at hm
      subst j
      have h10 := (mem_filter.mp hj).2
      omega
    rw [hT0, card_empty] at hTsmall
    omega

end Erdos151.Order67.RootCoverageGroup106
