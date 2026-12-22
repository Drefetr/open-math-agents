import Order67RootCoverageGroup106WarmCuts

/-! The three-old, three-regular profile forces a regular singleton to lose a spoke. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade)
open RootCoverageGroup398 (oldVertex outsideVertex oldSelected outsideSelected selected_card
  attachments attachment_cut B A regular disjoint_sides old_part_card)

theorem no_three_old_three_regular {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hO3 : (oldSelected S).card = 3)
    (hQ3 : (chosenRegular S).card = 3) : False := by
  let O := oldSelected S
  let U := outsideSelected S
  let Q := leftRegular S
  let d := fun v => 7 - spokes v
  let D := oldDef O d
  let t := (usedChosen rows S).card
  let s := oldShort rows O U
  let σ := leftShort rows S
  let L := leftContacts rows S
  change O.card = 3 at hO3
  have hSmall : (oldSelected S).card < 5 := by change O.card < 5; omega
  obtain ⟨h0, _, _⟩ := small_old_profile h hSmall
  obtain ⟨hTS, _, _, _, _⟩ := small_old_budget h hSmall
  change 1 ≤ t + s at hTS
  have hPrice := B_price_bound h
  change D + (chosenRegular S).card + t + s + σ + zeroShort rows S ≤ 4 at hPrice
  have hD : D = 0 := by omega
  have hσ : σ = 0 := by omega
  have ht : t = 1 := by
    by_contra! hn
    have ht0 : t = 0 := by omega
    have hh := count_omitted_shortage h
    change (5 - O.card) * (2 - (t + if (0 : Outside) ∈ U then 1 else 0)) ≤ s at hh
    rw [hO3, if_pos h0, ht0] at hh
    omega
  have hs : s = 0 := by omega
  have hBal := regular_left_count S
  change Q.card + (chosenRegular S).card = 4 at hBal
  have hQ1 : Q.card = 1 := by omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hQ1
  have haQ : a ∈ Q := ha.symm ▸ mem_singleton_self a
  have haR : a ∈ regular := (mem_sdiff.mp haQ).1
  have haU : a ∉ U := (mem_sdiff.mp haQ).2
  have hBal' := regular_contact_balance h
  change L + σ = 2 * Q.card at hBal'
  have hL2 : L = 2 := by omega
  have haAtt : attachments rows O a = 2 := by
    change (∑ j ∈ Q, attachments rows O j) = 2 at hL2
    rwa [ha, sum_singleton] at hL2
  obtain ⟨b, hb, hOmitted, _⟩ := one_active_no_shortage h h0 ht hs
  have hbR : b ∈ regular := (mem_inter.mp hb).2
  have hbU : b ∈ U := (mem_inter.mp hb).1
  have hb0 : b ≠ 0 := (mem_erase.mp hbR).1
  have h0b : (0 : Outside) ∉ ({b} : Finset Outside) := fun hm => hb0 (mem_singleton.mp hm).symm
  have hbT : b ∈ usedChosen rows S := by
    have hMissing : (univ \ O).Nonempty := card_pos.mp (by rw [old_part_card, hO3]; decide)
    obtain ⟨i, hi⟩ := hMissing
    have hm : b ∈ rows i := (mem_inter.mp ((hOmitted i (mem_sdiff.mp hi).2).symm ▸
      mem_insert_of_mem (mem_singleton_self b))).1
    exact mem_filter.mpr ⟨hb, card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hm⟩⟩⟩
  have hOcc : usedChosen rows S = {b} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hbT)
    (by rw [card_singleton]; exact ht.le) |>.symm
  have hChosen (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 :=
    old_def_zero_width rows O d h.deficit hD i hi
  have hOmitRow (i : Old) (hi : i ∉ O) : rows i = {0, b} := by
    have hHit := hOmitted i hi
    have hBrow : rows i ⊆ B := by
      have hBmem : b ∈ rows i := (mem_inter.mp (hHit.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1
      rcases outsideSupportKind (rows i) (h.independentRows i) with hB | hA
      · exact hB
      · exact False.elim ((mem_insert.mp (hA hBmem)).elim hb0
          (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hbR)))
    have hNoA : a ∉ rows i := by
      intro haRow
      have hInc : insert i (O.filter fun j => a ∈ rows j) ⊆ univ.filter (fun j : Old => a ∈ rows j) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp hj).elim (fun he => he.symm ▸ haRow) (fun hz => (mem_filter.mp hz).2)⟩
      have hC := card_le_card hInc
      rw [card_insert_of_notMem (fun hm => hi (mem_filter.mp hm).1)] at hC
      change attachments rows O a + 1 ≤ attachments rows univ a at hC
      have hCap := attachment_le rows h.degree univ a
      rw [(show ∀ j ∈ regular, outsideCap j = 2 by decide +kernel) a haR] at hCap
      omega
    have hSub : rows i ⊆ U := by
      intro j hj
      by_contra hNo
      have hjR : j ∈ regular := mem_erase.mpr ⟨fun he => hNo (he.symm ▸ h0), hBrow hj⟩
      have hJQ : j ∈ Q := mem_sdiff.mpr ⟨hjR, hNo⟩
      rw [ha] at hJQ
      exact hNoA ((mem_singleton.mp hJQ) ▸ hj)
    exact (inter_eq_left.mpr hSub).symm.trans hHit
  let C := degreeSixLabel outside rows spokes
  have h0Grade : C.grade (outsideVertex 0) ≤ 9 := by
    have hh : attachments rows univ 0 ≤ 5 - O.card := selected_attachment_upper h.independent h0
    change (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 9
    rw [degreeSixLabel_grade, degree_outside, show outsideDegree 0 = 0 by decide +kernel, Nat.zero_add]
    have := bounds.zeroMark (outsideVertex 0)
    omega
  have hOld (i : Old) : C.grade (oldVertex i) ≤ 9 := by
    apply grade_le_of_degree_four bounds
    rw [degree_old]
    by_cases hi : i ∈ O
    · have := hChosen i hi
      omega
    · rw [hOmitRow i hi, card_insert_of_notMem h0b, card_singleton]
      decide
  have hRegTen (j : Outside) (hj : j ∈ regular) (hg : C.grade (outsideVertex j) = 10) : j ∈ ({a, b} : Finset Outside) := by
    by_cases hu : j ∈ U
    · have htJ : j ∈ usedChosen rows S := mem_filter.mpr ⟨mem_inter.mpr ⟨hu, hj⟩, outside_ten_attached bounds hg⟩
      rw [hOcc] at htJ
      exact mem_insert_of_mem htJ
    · have hjQ : j ∈ Q := mem_sdiff.mpr ⟨hj, hu⟩
      rw [ha] at hjQ
      rw [mem_singleton.mp hjQ]
      exact mem_insert_self _ _
  have hCostA : (∑ j ∈ A, attachments rows O j) ≤ 1 := by
    have hDis : Disjoint Q A := disjoint_sides.mono_left (fun j hj => mem_of_mem_erase (mem_sdiff.mp hj).1)
    have hS : L + (∑ j ∈ A, attachments rows O j) ≤ 3 := by
      change (∑ j ∈ Q, attachments rows O j) + (∑ j ∈ A, attachments rows O j) ≤ 3
      rw [← sum_union hDis, ← attachment_cut]
      simpa only [sum_const, smul_eq_mul, Nat.mul_one, hO3] using
        sum_le_sum (s := O) (fun i hi => (card_le_card inter_subset_left).trans (hChosen i hi))
    omega
  have hAten (Y : Finset Outside) (hSub : Y ⊆ A) (hHot : ∀ j ∈ Y, C.grade (outsideVertex j) = 10) : Y.card ≤ 1 := by
    calc
      _ = ∑ _ ∈ Y, (1 : Nat) := by simp
      _ ≤ ∑ j ∈ Y, attachments rows O j := by
        apply sum_le_sum
        intro j hj
        obtain ⟨i, hi⟩ := card_pos.mp (outside_ten_attached bounds (hHot j hj))
        have hiJ := (mem_filter.mp hi).2
        have hiO : i ∈ O := by
          by_contra hn
          rw [hOmitRow i hn] at hiJ
          have hn0 : j ≠ 0 := fun he => (show (0 : Outside) ∉ A by decide) (he ▸ hSub hj)
          have hjb : j = b := mem_singleton.mp ((mem_insert.mp hiJ).resolve_left hn0)
          exact Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hbR) (hjb ▸ hSub hj)
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hiO, hiJ⟩⟩
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)).trans hCostA
  have hOutsideHot (V : Finset Vertex) (hI : ∀ i ∈ V, ∀ j ∈ V, ¬ (graph outside rows).Adj i j)
      (Y : Finset Outside) (hSub : Y ⊆ outsideSelected V) (hTen : ∀ j ∈ Y, C.grade (outsideVertex j) = 10) :
      Y.card ≤ 2 := by
    have hNo0 : (0 : Outside) ∉ Y := fun hj => by have := hTen _ hj; omega
    rcases outsideSupportKind (outsideSelected V) (fun i hi j hj he =>
      hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr he)) with hB | hA
    · have hS : Y ⊆ ({a, b} : Finset Outside) := fun j hj => hRegTen j
        (mem_erase.mpr ⟨fun he => hNo0 (he ▸ hj), hB (hSub hj)⟩) (hTen j hj)
      exact (card_le_card hS).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
    · exact (hAten Y (fun j hj => (mem_insert.mp (hA (hSub hj))).resolve_left (fun he => hNo0 (he ▸ hj))) hTen).trans (by decide)
  have hWarm : WarmZeroProfile rows spokes := by
    refine ⟨h0Grade, ?_, ?_⟩
    · have he : (univ.filter fun i : Old => C.grade (oldVertex i) = 10) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => by have := hOld i; have ht := (mem_filter.mp hi).2; omega
      change (univ.filter fun i : Old => C.grade (oldVertex i) = 10).card ≤ 1
      rw [he, card_empty]
      decide
    · intro V hRoot hI
      have hCount := highTens_count C V hRoot
      have hOld0 : ((oldSelected V).filter fun i => C.grade (oldVertex i) = 10) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => by have := hOld i; have ht := (mem_filter.mp hi).2; omega
      rw [hOld0, card_empty, Nat.zero_add] at hCount
      have ht := hOutsideHot V hI _ (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
      change (highTens C V).card ≤ 3
      omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < attachments rows O a by omega)
  have hxO := (mem_filter.mp hx).1
  have hxEq : rows x = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hx).2)
    (by rw [card_singleton]; exact hChosen x hxO)).symm
  have hx1 : (rows x).card = 1 := by rw [hxEq, card_singleton]
  have hx7 : spokes (oldVertex x) = 7 := by
    have hxD : d (oldVertex x) ≤ D := single_le_sum (f := fun i => d (oldVertex i)) (fun _ _ => Nat.zero_le _) hxO
    have hxTop := bounds.zeroMark (oldVertex x)
    change 7 - spokes (oldVertex x) ≤ D at hxD
    omega
  obtain ⟨V, ⟨hz, hRank⟩, hxV, hI⟩ := warm_singleton_rank ambient bounds hWarm hx1 hx7
  let W := outsideSelected V
  let Y := W.erase 0
  rcases hRank with ⟨hRoot, hW, hU, hKeep, hG, hE⟩ | ⟨hRoot, hW, hU, hG, _⟩ |
    ⟨hRoot, hW, hU, hKeep, hG⟩
  · have haW : a ∈ W := hKeep (hxEq.symm ▸ mem_singleton_self a)
    have hWB : W ⊆ B := (outsideSupportKind W (fun i hi j hj he => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      ((adj_outside_outside rows i j).mpr he))).resolve_right (fun hA => (mem_insert.mp (hA haW)).elim
        (mem_erase.mp haR).1 (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase haR)))
    change (∑ v ∈ V, C.grade v) = 39 at hG
    have hg : (∑ v ∈ V, C.grade v) + 1 = 10 * V.card := by rw [hG, hW]
    have ht := warm_exact_positive_tens bounds h0Grade hz hg
    have hSub : Y ⊆ {a, b} := fun j hj => hRegTen j
      (mem_erase.mpr ⟨(mem_erase.mp hj).1, hWB (mem_of_mem_erase hj)⟩) (ht j hj)
    have hY2 : Y.card = 2 := by rw [show Y = W.erase 0 by rfl, card_erase_of_mem hz, hU]
    have hEq : Y = {a, b} := eq_of_subset_of_card_le hSub
      (by rw [hY2]; exact (card_insert_le _ _).trans (by rw [card_singleton]))
    have hbW : b ∈ W := mem_of_mem_erase (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self b))
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ \ O).card by rw [old_part_card, hO3]; decide)
    have hHit := zero_excess_old_hits x V hx1 hRoot hI hE i
    have hPair : ({0, b} : Finset Outside) ⊆ rows i ∩ W := by
      rw [hOmitRow i (mem_sdiff.mp hi).2]
      exact subset_inter Subset.rfl (insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr hbW⟩)
    have hC := card_le_card hPair
    rw [card_insert_of_notMem h0b, card_singleton] at hC
    change (rows i ∩ W).card ≤ 1 at hHit
    omega
  · change (∑ v ∈ V, C.grade v) = 49 at hG
    have hg : (∑ v ∈ V, C.grade v) + 1 = 10 * V.card := by rw [hG, hW]
    have hY3 : Y.card = 3 := by rw [show Y = W.erase 0 by rfl, card_erase_of_mem hz, hU]
    have hHot := hOutsideHot V hI Y (erase_subset _ _) (warm_exact_positive_tens bounds h0Grade hz hg)
    omega
  · have hSub : oldSelected V ⊆ O.erase x := by
      intro i hi
      refine mem_erase.mpr ⟨fun he => hxV (he ▸ (mem_filter.mp hi).2), ?_⟩
      by_contra hNo
      have hIZ : (0 : Outside) ∈ rows i := by rw [hOmitRow i hNo]; exact mem_insert_self _ _
      exact hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hz).2 ((adj_old_outside rows i 0).mpr hIZ)
    have hC2 := card_le_card hSub
    rw [card_erase_of_mem hxO, hO3] at hC2
    have hParts := selected_card V
    rw [if_neg hRoot, Nat.zero_add, hW] at hParts
    have hSide := outsideSupportKind W (fun i hi j hj he => hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      ((adj_outside_outside rows i j).mpr he))
    have hE := outside_high_excess (rows := rows) (spokes := spokes) x V hSide
    rw [card_erase_of_mem hz] at hE
    have hGrade (v : Vertex) : C.grade v ≤ 10 := bounds.grade v
    have hG2 := grade_sum_tens hGrade V
    have hT := hWarm.rowTens V hRoot hI
    change (highTens C V).card ≤ 3 at hT
    change 63 + C.excess (oldVertex x) V ≤ ∑ v ∈ V, C.grade v at hG
    change _ ≤ C.excess (oldVertex x) V at hE
    omega

end Erdos151.Order67.RootCoverageGroup106
