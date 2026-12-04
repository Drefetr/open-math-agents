import Order67RootCoverageGroup106SingletonRank
import Order67RootCoverageGroup106BProfile

/-! Uniform elimination of the four-old global profiles. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_grade)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected attachments attachment_cut
  B A regular A_card old_part_card disjoint_sides)

private theorem grade_ten_degree {rows : Rows} {spokes : Vertex → Nat} (bounds : Bounds outside rows spokes)
    (v : Vertex) (hG : (degreeSixLabel outside rows spokes).grade v = 10) :
    (neighbors outside rows v).card = 5 := by
  have hHi := bounds.degree v
  have hNoTD := bounds.noTD v hG
  rw [degreeSixLabel_grade] at hG
  omega

theorem four_old_cold_zero {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (bounds : Bounds outside rows spokes) (h : GlobalSupport rows S (fun v => 7 - spokes v))
    (hFour : (oldSelected S).card = 4) : ColdZeroProfile rows spokes := by
  let L := degreeSixLabel outside rows spokes
  let O := oldSelected S
  let U := outsideSelected S
  let d := fun v => 7 - spokes v
  let q := (chosenRegular S).card
  change O.card = 4 at hFour
  have hSmall : O.card < 5 := by omega
  obtain ⟨h0, _, hQ3⟩ := small_old_profile h hSmall
  obtain ⟨_, hD, _, hWidth, hAcount⟩ := small_old_budget h hSmall
  change q ≤ 3 at hQ3
  change (∑ a ∈ A, attachments rows O a) ≤ q - 1 at hAcount
  have hZero : L.grade (outsideVertex 0) ≤ 8 := by
    have hh : attachments rows univ 0 ≤ 5 - O.card := selected_attachment_upper h.independent h0
    change (degreeSixLabel outside rows spokes).grade (outsideVertex 0) ≤ 8
    rw [degreeSixLabel_grade, degree_outside, show outsideDegree 0 = 0 by decide +kernel, Nat.zero_add]
    have hb := bounds.zeroMark (outsideVertex 0)
    omega
  have hOld (i : Old) (hi : i ∈ O) : L.grade (oldVertex i) ≤ 9 := by
    have hSmall : d (oldVertex i) ≤ oldDef O d := single_le_sum (f := fun i => d (oldVertex i))
      (fun _ _ => Nat.zero_le _) hi
    apply grade_le_of_degree_four bounds
    rw [degree_old]
    have hw := hWidth i hi
    change (rows i).card ≤ 1 + d (oldVertex i) at hw
    change oldDef O d ≤ 1 at hD
    omega
  have hRare : (univ.filter fun i : Old => L.grade (oldVertex i) = 10).card ≤ 1 := by
    have hSub : (univ.filter fun i : Old => L.grade (oldVertex i) = 10) ⊆ univ \ O := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _, fun hio => ?_⟩
      have hh := hOld i hio
      have h10 := (mem_filter.mp hi).2
      omega
    exact (card_le_card hSub).trans (by rw [old_part_card, hFour])
  refine ⟨hZero, hRare, ?_⟩
  intro V hRoot hInd
  let P := oldSelected V
  let W := outsideSelected V
  let X := P.filter (fun i => L.grade (oldVertex i) = 10)
  let Y := W.filter (fun j => L.grade (outsideVertex j) = 10)
  have hSplit := highTens_count L V hRoot
  change (highTens L V).card = X.card + Y.card at hSplit
  have hX : X.card ≤ 1 := (card_le_card (filter_subset_filter _ (subset_univ P))).trans hRare
  have hSide := outsideSupportKind W (fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha))
  have hY0 : (0 : Outside) ∉ Y := by
    intro hh
    have he := (mem_filter.mp hh).2
    omega
  have hL (j : Outside) (hj : j ∈ Y) : (neighbors outside rows (outsideVertex j)).card = 5 :=
    grade_ten_degree bounds _ (mem_filter.mp hj).2
  rw [hSplit]
  rcases hSide with hB | hA
  · have hSub : Y ⊆ leftRegular S := by
      intro j hj
      have hj0 : j ≠ 0 := fun he => hY0 (he ▸ hj)
      have hjR : j ∈ regular := mem_erase.mpr ⟨hj0, hB (mem_filter.mp hj).1⟩
      refine mem_sdiff.mpr ⟨hjR, fun hu => ?_⟩
      have ha : attachments rows univ j ≤ 5 - O.card := selected_attachment_upper h.independent hu
      have hd := hL j hj
      rw [degree_outside, outsideDegree_eq, if_neg hj0, if_pos hjR] at hd
      omega
    have hl := card_le_card hSub
    have hBal := regular_left_count S
    have hMin := h.twoRegular
    change 2 ≤ (chosenRegular S).card at hMin
    omega
  · by_cases hEmpty : X.card = 0
    · have hC : Y.card ≤ 3 := (card_le_card fun j hj =>
        (mem_insert.mp (hA (mem_filter.mp hj).1)).resolve_left (fun he => hY0 (he ▸ hj))).trans A_card.le
      omega
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hEmpty)
      have hxO : x ∉ O := fun xO => by have h9 := hOld x xO; have h10 := (mem_filter.mp hx).2; omega
      have hOeq : O = univ.erase x := by
        apply eq_of_subset_of_card_le
        · exact fun j hj => mem_erase.mpr ⟨fun he => hxO (he ▸ hj), mem_univ _⟩
        · rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hFour]
      have hxW : (rows x).card = 4 := by
        have hd := grade_ten_degree bounds (oldVertex x) (mem_filter.mp hx).2
        rw [degree_old] at hd
        omega
      have hYA : Y ⊆ A := fun j hj => (mem_insert.mp (hA (mem_filter.mp hj).1)).resolve_left
        (fun he => hY0 (he ▸ hj))
      rcases outsideSupportKind (rows x) (h.independentRows x) with hXB | hXA
      · have hY2 : Y.card ≤ 2 := by
          have hQ2 : q - 1 ≤ 2 := by omega
          have hAA : (∑ j ∈ A, attachments rows O j) ≤ 2 := hAcount.trans hQ2
          calc
            _ = ∑ _ ∈ Y, (1 : Nat) := by simp
            _ ≤ ∑ j ∈ Y, attachments rows O j := by
              apply sum_le_sum
              intro j hj
              have hd := hL j hj
              have hBase : ∀ j ∈ A, outsideDegree j = 4 := by decide +kernel
              have hAtt : attachments rows univ j = 1 := by rw [degree_outside, hBase j (hYA hj)] at hd; omega
              obtain ⟨i, hi⟩ := card_pos.mp (by rw [hAtt]; decide : 0 < attachments rows univ j)
              have hin := (mem_filter.mp hi).2
              have hNe : i ≠ x := fun he => Finset.disjoint_left.mp disjoint_sides (hXB (he ▸ hin)) (hYA hj)
              have hiO : i ∈ O := by rw [hOeq]; exact mem_erase.mpr ⟨hNe, mem_univ _⟩
              exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hiO, hin⟩⟩
            _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hYA (fun _ _ _ => Nat.zero_le _)).trans hAA
        omega
      · have he : rows x = insert 0 A := eq_of_subset_of_card_le hXA (by rw [hxW]; decide +kernel)
        have hYempty : Y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro j hj
          have hjIn : j ∈ rows x := by rw [he]; exact mem_insert_of_mem (hYA hj)
          exact hInd _ (mem_filter.mp (mem_filter.mp hx).1).2 _ (mem_filter.mp (mem_filter.mp hj).1).2
            ((adj_old_outside rows x j).mpr hjIn)
        rw [hYempty, card_empty]
        omega

theorem resident_regular_singleton_spoke_drop {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex} {x : Old} {j : Outside}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hFour : (oldSelected S).card = 4)
    (hx : x ∈ oldSelected S) (hj : j ∈ leftRegular S) (hxJ : rows x = {j}) : spokes (oldVertex x) ≤ 6 := by
  have hg7 := bounds.zeroMark (oldVertex x)
  by_contra! hNo
  have h7 : spokes (oldVertex x) = 7 := by omega
  have hX : (rows x).card = 1 := by rw [hxJ, card_singleton]
  obtain ⟨V, hXmiss, _, hZ, _, hVO, hRet, hI, _⟩ :=
    cold_singleton_rank ambient bounds (four_old_cold_zero bounds h hFour) hX h7
  let O := oldSelected S
  let D := oldDef O (fun v => 7 - spokes v)
  let L := leftContacts rows S
  let q := (chosenRegular S).card
  let t := (usedChosen rows S).card
  let s := oldShort rows O (outsideSelected S)
  let σ := leftShort rows S
  change O.card = 4 at hFour
  have hVOeq : oldSelected V = univ.erase x := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun he => hXmiss (he ▸ (mem_filter.mp hi).2), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hVO]
  have hjV : j ∈ outsideSelected V := hRet (hxJ.symm ▸ mem_singleton_self j)
  have hAtt : attachments rows O j = 1 := by
    have he : O.filter (fun i => j ∈ rows i) = {x} := by
      ext i
      constructor
      · intro hi
        by_contra hNi
        have hxNe : i ≠ x := fun he => hNi (mem_singleton.mpr he)
        have hiV : i ∈ oldSelected V := by rw [hVOeq]; exact mem_erase.mpr ⟨hxNe, mem_univ _⟩
        exact hI _ (mem_filter.mp hiV).2 _ (mem_filter.mp hjV).2 ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)
      · intro hi
        obtain rfl := mem_singleton.mp hi
        exact mem_filter.mpr ⟨hx, hxJ.symm ▸ mem_singleton_self j⟩
    change (O.filter fun i => j ∈ rows i).card = 1
    rw [he, card_singleton]
  have hSmall : O.card < 5 := by omega
  obtain ⟨h0, _, hQmax⟩ := small_old_profile h hSmall
  obtain ⟨hTS, _, hLower, _, _⟩ := small_old_budget h hSmall
  change 1 ≤ t + s at hTS
  change (5 - q) + D ≤ L at hLower
  change q ≤ 3 at hQmax
  have hQmin : 2 ≤ q := h.twoRegular
  have hQ := regular_left_count S
  change (leftRegular S).card + q = 4 at hQ
  have hRest : (∑ a ∈ (leftRegular S).erase j, attachments rows O a) ≤ 2 * ((leftRegular S).card - 1) := by
    rw [← card_erase_of_mem hj, show 2 * ((leftRegular S).erase j).card =
      ∑ _ ∈ (leftRegular S).erase j, (2 : Nat) by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro a ha
    have hCap : ∀ a ∈ regular, outsideCap a = 2 := by decide +kernel
    exact (hCap a (mem_sdiff.mp (mem_of_mem_erase ha)).1) ▸ attachment_le rows h.degree O a
  have hS := sum_erase_add (leftRegular S) (attachments rows O) hj
  change (∑ a ∈ (leftRegular S).erase j, attachments rows O a) + attachments rows O j = L at hS
  have hBalance := regular_contact_balance h
  change L + σ = 2 * (leftRegular S).card at hBalance
  have hPrice := B_price_bound h
  change D + q + t + s + σ + zeroShort rows S ≤ 4 at hPrice
  have hTight : t + s = 1 := by omega
  have hY : (univ \ O).Nonempty := card_pos.mp (by rw [old_part_card]; omega)
  obtain ⟨y, hy⟩ := hY
  have hyn : y ∉ O := (mem_sdiff.mp hy).2
  have hy0 : (0 : Outside) ∈ rows y := sole_omitted_hits_zero h h0 hTight hyn
  have hyV : y ∈ oldSelected V := by rw [hVOeq]; exact mem_erase.mpr ⟨fun he => hyn (he.symm ▸ hx), mem_univ _⟩
  exact hI _ (mem_filter.mp hyV).2 _ (mem_filter.mp hZ).2 ((adj_old_outside rows y 0).mpr hy0)

theorem no_four_old {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {S : Finset Vertex}
    (ambient : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (h : GlobalSupport rows S (fun v => 7 - spokes v)) (hFour : (oldSelected S).card = 4) : False := by
  let O := oldSelected S
  let Q := leftRegular S
  let d := fun v => 7 - spokes v
  let D := oldDef O d
  let L := leftContacts rows S
  have hSmall : (oldSelected S).card < 5 := by omega
  obtain ⟨_, _, hQmax⟩ := small_old_profile h hSmall
  obtain ⟨_, hD, hL, hW, _⟩ := small_old_budget h hSmall
  have hBound (i : Old) (hi : i ∈ O) : (rows i ∩ Q).card ≤ 2 * d (oldVertex i) := by
    have hDpoint : d (oldVertex i) ≤ D := single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) hi
    have hWi := hW i hi
    change (rows i).card ≤ 1 + d (oldVertex i) at hWi
    have hRow : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
    by_cases hSome : (rows i ∩ Q).Nonempty
    · obtain ⟨j, hj⟩ := hSome
      by_cases hOne : (rows i).card = 1
      · have hEq : rows i = {j} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hj).1)
          (by rw [card_singleton, hOne])).symm
        have hDrop := resident_regular_singleton_spoke_drop ambient bounds h hFour hi (mem_inter.mp hj).2 hEq
        change (rows i ∩ Q).card ≤ 2 * (7 - spokes (oldVertex i))
        omega
      · have hPos := card_pos.mpr ⟨j, (mem_inter.mp hj).1⟩
        omega
    · rw [not_nonempty_iff_eq_empty.mp hSome, card_empty]
      exact Nat.zero_le _
  have hSum : L ≤ 2 * D := by
    change (∑ j ∈ Q, attachments rows O j) ≤ 2 * ∑ i ∈ O, d (oldVertex i)
    rw [← attachment_cut, mul_sum]
    exact sum_le_sum hBound
  change D ≤ 1 at hD
  change (5 - (chosenRegular S).card) + D ≤ L at hL
  omega

end Erdos151.Order67.RootCoverageGroup106
