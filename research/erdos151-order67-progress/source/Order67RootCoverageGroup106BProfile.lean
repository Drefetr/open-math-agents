import Order67RootCoverageGroup106Actual

/-! Chosen-old counts and tight B-side prices for topology 106. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected selected_card
  old_part_card attachments attachment_cut B A regular regular_card disjoint_sides)

def leftRegular (S : Finset Vertex) : Finset Outside := regular \ outsideSelected S
def chosenRegular (S : Finset Vertex) : Finset Outside := outsideSelected S ∩ regular
def usedChosen (rows : Rows) (S : Finset Vertex) : Finset Outside :=
  (chosenRegular S).filter fun a => 0 < attachments rows univ a
def leftShort (rows : Rows) (S : Finset Vertex) : Nat :=
  ∑ j ∈ leftRegular S, (2 - attachments rows (oldSelected S) j)
def leftContacts (rows : Rows) (S : Finset Vertex) : Nat :=
  ∑ j ∈ leftRegular S, attachments rows (oldSelected S) j
def zeroShort (rows : Rows) (S : Finset Vertex) : Nat :=
  if (0 : Outside) ∈ outsideSelected S then 0 else 2 - attachments rows (oldSelected S) 0

theorem chosen_old_misses {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) {i : Old} (hi : i ∈ oldSelected S) :
    Disjoint (rows i) (outsideSelected S) := by
  exact Finset.disjoint_left.mpr fun j hj hu =>
    h.independent _ (mem_filter.mp hi).2 _ (mem_filter.mp hu).2 ((adj_old_outside rows i j).mpr hj)

theorem outside_count {U : Finset Outside} (hU : U ⊆ B) :
    U.card = (U ∩ regular).card + (if (0 : Outside) ∈ U then 1 else 0) := by
  have he : U ∩ regular = U.erase 0 := by
    ext j
    exact ⟨fun h => mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp h).2).1, (mem_inter.mp h).1⟩,
      fun h => mem_inter.mpr ⟨(mem_erase.mp h).2, mem_erase.mpr ⟨(mem_erase.mp h).1, hU (mem_erase.mp h).2⟩⟩⟩
  rw [he]
  by_cases h0 : (0 : Outside) ∈ U
  · rw [if_pos h0, card_erase_of_mem h0]
    have := card_pos.mpr ⟨0, h0⟩
    omega
  · rw [if_neg h0, erase_eq_of_notMem h0, Nat.add_zero]

theorem B_cross_zero {U : Finset Outside} (hU : U ⊆ B) {a : Outside} (ha : a ∈ B) :
    outsideCross U a = 0 := by
  have hN : ∀ a ∈ B, outsideNeighbors a ⊆ A := by decide +kernel
  unfold outsideCross
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_sides.mono hU (hN a ha)), card_empty]

theorem regular_left_count (S : Finset Vertex) : (leftRegular S).card + (chosenRegular S).card = 4 := by
  simpa [leftRegular, chosenRegular, inter_comm, regular_card] using card_sdiff_add_card_inter regular (outsideSelected S)

theorem regular_contact_balance {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) : leftContacts rows S + leftShort rows S = 2 * (leftRegular S).card := by
  rw [leftContacts, leftShort, ← sum_add_distrib]
  rw [show 2 * (leftRegular S).card = ∑ _ ∈ leftRegular S, (2 : Nat) by simp [Nat.mul_comm]]
  apply sum_congr rfl
  intro j hj
  have hc := attachment_le rows h.degree (oldSelected S) j
  rw [(show ∀ j ∈ regular, outsideCap j = 2 by decide +kernel) j (mem_sdiff.mp hj).1] at hc
  omega

theorem B_price_bound {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) :
    oldDef (oldSelected S) d + (chosenRegular S).card + (usedChosen rows S).card +
      oldShort rows (oldSelected S) (outsideSelected S) + leftShort rows S + zeroShort rows S ≤ 4 := by
  let U := outsideSelected S
  let O := oldSelected S
  let Y := chosenRegular S
  let T := usedChosen rows S
  let Q := leftRegular S
  have hDef : Y.card + T.card ≤ outsideDef U d := by
    have hp (j : Outside) (hj : j ∈ Y) : 1 + (if 0 < attachments rows univ j then 1 else 0) ≤ d (outsideVertex j) := by
      have hjR := (mem_inter.mp hj).2
      have hj0 := (mem_erase.mp hjR).1
      have hd := h.deficit (outsideVertex j)
      rw [degree_outside, outsideDegree_eq, if_neg hj0, if_pos hjR] at hd
      by_cases ht : 0 < attachments rows univ j
      · rw [if_pos ht]
        have hLarge : 4 ≤ 3 + attachments rows univ j := by omega
        rw [degree_deficit_large hLarge] at hd
        exact hd
      · rw [if_neg ht]
        rw [Nat.eq_zero_of_not_pos ht] at hd
        exact hd
    have hSum := sum_le_sum (s := Y) hp
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, ← sum_filter] at hSum
    simp only [sum_const, smul_eq_mul, Nat.mul_one] at hSum
    change Y.card + T.card ≤ _ at hSum
    exact hSum.trans (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _))
  have hShort : leftShort rows S + zeroShort rows S ≤ outsideShort rows O U := by
    let f := fun j : Outside => 2 - (outsideCross U j + attachments rows O j)
    have hFB : (∑ j ∈ Q, f j) = leftShort rows S := by
      apply sum_congr rfl
      intro j hj
      have hb : j ∈ B := mem_of_mem_erase (mem_sdiff.mp hj).1
      rw [show f j = 2 - (outsideCross U j + attachments rows O j) by rfl,
        B_cross_zero h.outsideB hb, Nat.zero_add]
    have h0F : f 0 = 2 - attachments rows O 0 := by
      rw [show f 0 = 2 - (outsideCross U 0 + attachments rows O 0) by rfl,
        B_cross_zero h.outsideB (by decide : (0 : Outside) ∈ B), Nat.zero_add]
    by_cases h0 : (0 : Outside) ∈ U
    · simp only [zeroShort, show (0 : Outside) ∈ outsideSelected S from h0, if_true, Nat.add_zero]
      rw [← hFB]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩)
        (fun _ _ _ => Nat.zero_le _)
    · simp only [zeroShort, show (0 : Outside) ∉ outsideSelected S from h0, if_false]
      rw [← hFB, ← h0F, Nat.add_comm, ← sum_insert (show (0 : Outside) ∉ Q from fun hm =>
        (mem_erase.mp (mem_sdiff.mp hm).1).1 rfl)]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_sdiff.mpr ⟨mem_univ _,
        (mem_insert.mp hj).elim (fun he => he.symm ▸ h0) (fun hk => (mem_sdiff.mp hk).2)⟩)
        (fun _ _ _ => Nat.zero_le _)
  have hPrice := global_price_lower rows S d h.omitRoot
  change oldDef O d + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤ _ at hPrice
  change oldDef O d + Y.card + T.card + oldShort rows O U + leftShort rows S + zeroShort rows S ≤ 4
  have hb := h.price
  omega

theorem row_chosen_contacts {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (i : Old) : rows i ∩ outsideSelected S ⊆
      if (0 : Outside) ∈ outsideSelected S then insert 0 (usedChosen rows S) else usedChosen rows S := by
  intro j hj
  obtain ⟨hi, hu⟩ := mem_inter.mp hj
  by_cases hj0 : j = 0
  · subst j
    simp [hu]
  · have hr : j ∈ regular := mem_erase.mpr ⟨hj0, h.outsideB hu⟩
    have ht : j ∈ usedChosen rows S := mem_filter.mpr ⟨mem_inter.mpr ⟨hu, hr⟩,
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩
    split <;> simp [ht]

theorem count_row_chosen_contacts {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (i : Old) : (rows i ∩ outsideSelected S).card ≤
      (usedChosen rows S).card + (if (0 : Outside) ∈ outsideSelected S then 1 else 0) := by
  have hp := card_le_card (row_chosen_contacts h i)
  by_cases h0 : (0 : Outside) ∈ outsideSelected S
  · rw [if_pos h0, card_insert_of_notMem (show (0 : Outside) ∉ usedChosen rows S from fun ht =>
      (mem_erase.mp (mem_inter.mp (mem_filter.mp ht).1).2).1 rfl)] at hp
    simpa [h0] using hp
  · simpa [h0] using hp

theorem count_omitted_shortage {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) :
    (5 - (oldSelected S).card) * (2 - ((usedChosen rows S).card +
      if (0 : Outside) ∈ outsideSelected S then 1 else 0)) ≤ oldShort rows (oldSelected S) (outsideSelected S) := by
  rw [← old_part_card]
  let c := 2 - ((usedChosen rows S).card + if (0 : Outside) ∈ outsideSelected S then 1 else 0)
  change (univ \ oldSelected S).card * c ≤ _
  rw [show (univ \ oldSelected S).card * c = ∑ _ ∈ univ \ oldSelected S, c by simp]
  exact sum_le_sum fun i _ => Nat.sub_le_sub_left (count_row_chosen_contacts h i) _

theorem one_active_no_shortage {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (h0 : (0 : Outside) ∈ outsideSelected S)
    (ht : (usedChosen rows S).card = 1) (hs : oldShort rows (oldSelected S) (outsideSelected S) = 0) :
    ∃ j ∈ chosenRegular S,
      (∀ i ∉ oldSelected S, rows i ∩ outsideSelected S = {0, j}) ∧ 3 ≤ (oldSelected S).card := by
  obtain ⟨j, hj⟩ := card_eq_one.mp ht
  have hjT : j ∈ usedChosen rows S := hj.symm ▸ mem_singleton_self j
  have hjY := (mem_filter.mp hjT).1
  have hj0 := (mem_erase.mp (mem_inter.mp hjY).2).1
  have hRows (i : Old) (hi : i ∉ oldSelected S) : rows i ∩ outsideSelected S = {0, j} := by
    have hSub := row_chosen_contacts h i
    rw [if_pos h0, hj] at hSub
    have hc : 2 - (rows i ∩ outsideSelected S).card ≤ oldShort rows (oldSelected S) (outsideSelected S) :=
      single_le_sum (f := fun k => 2 - (rows k ∩ outsideSelected S).card) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    have hPair : ({0, j} : Finset Outside).card = 2 := by rw [card_insert_of_notMem (by simpa using hj0.symm), card_singleton]
    exact eq_of_subset_of_card_le hSub (by rw [hPair]; omega)
  refine ⟨j, hjY, hRows, ?_⟩
  have hSub : univ \ oldSelected S ⊆ univ.filter fun i : Old => j ∈ rows i := by
    intro i hi
    have hh := hRows i (mem_sdiff.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (hh.symm ▸ mem_insert_of_mem (mem_singleton_self j))).1⟩
  have hBound := card_le_card hSub
  change (univ \ oldSelected S).card ≤ attachments rows univ j at hBound
  rw [old_part_card] at hBound
  have hCap := attachment_le rows h.degree univ j
  rw [(show ∀ a ∈ regular, outsideCap a = 2 by decide +kernel) j (mem_inter.mp hjY).2] at hCap
  omega

theorem sole_omitted_hits_zero {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d)
    (h0 : (0 : Outside) ∈ outsideSelected S)
    (hTS : (usedChosen rows S).card + oldShort rows (oldSelected S) (outsideSelected S) = 1)
    {i : Old} (hi : i ∉ oldSelected S) : (0 : Outside) ∈ rows i := by
  by_cases ht : (usedChosen rows S).card = 0
  · have he : usedChosen rows S = ∅ := card_eq_zero.mp ht
    have hR := row_chosen_contacts h i
    rw [if_pos h0, he, insert_empty_eq] at hR
    have hs : 2 - (rows i ∩ outsideSelected S).card ≤ oldShort rows (oldSelected S) (outsideSelected S) :=
      single_le_sum (f := fun k => 2 - (rows k ∩ outsideSelected S).card) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    have hEq : rows i ∩ outsideSelected S = {0} := eq_of_subset_of_card_le hR (by rw [card_singleton]; omega)
    exact (mem_inter.mp (hEq.symm ▸ mem_singleton_self (0 : Outside))).1
  · have ht1 : (usedChosen rows S).card = 1 := by omega
    have hs0 : oldShort rows (oldSelected S) (outsideSelected S) = 0 := by omega
    obtain ⟨j, _, hj, _⟩ := one_active_no_shortage h h0 ht1 hs0
    exact (mem_inter.mp ((hj i hi).symm ▸ mem_insert_self 0 ({j} : Finset Outside))).1

theorem small_old_profile {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hSmall : (oldSelected S).card < 5) :
    (0 : Outside) ∈ outsideSelected S ∧ 3 ≤ (oldSelected S).card ∧ (chosenRegular S).card ≤ 3 := by
  let U := outsideSelected S
  let O := oldSelected S
  let i := O.card
  let q := (chosenRegular S).card
  let t := (usedChosen rows S).card
  let s := oldShort rows O U
  let D := oldDef O d
  let σ := leftShort rows S
  let Z := zeroShort rows S
  let L := leftContacts rows S
  have hBudget := B_price_bound h
  change D + q + t + s + σ + Z ≤ 4 at hBudget
  have hShort := count_omitted_shortage h
  change (5 - i) * (2 - (t + if (0 : Outside) ∈ U then 1 else 0)) ≤ s at hShort
  have hParts := selected_card S
  rw [if_neg h.omitRoot, Nat.zero_add] at hParts
  have hU := outside_count h.outsideB
  change S.card = i + U.card at hParts
  change U.card = q + (if (0 : Outside) ∈ U then 1 else 0) at hU
  have hWidth := h.width
  have hP := regular_contact_balance h
  have hQ := regular_left_count S
  change (leftRegular S).card + q = 4 at hQ
  change L + σ = 2 * (leftRegular S).card at hP
  change i < 5 at hSmall
  have hMin : 2 ≤ q := h.twoRegular
  by_cases h0 : (0 : Outside) ∈ U
  · change (0 : Outside) ∈ U ∧ 3 ≤ i ∧ q ≤ 3
    rw [if_pos h0, Nat.add_one] at hU
    rw [if_pos h0] at hShort
    have hAtLeast : 2 - (t + 1) ≤ s :=
      (Nat.le_mul_of_pos_left _ (by omega)).trans hShort
    have hQmax : q ≤ 3 := by omega
    refine ⟨h0, ?_, hQmax⟩
    by_contra! hi
    have hQ3 : q = 3 := by omega
    have ht1 : t = 1 := by
      by_cases ht : t = 0
      · rw [ht] at hShort
        simp at hShort
        omega
      · omega
    have hs0 : s = 0 := by omega
    have hx := (one_active_no_shortage h h0 ht1 hs0).choose_spec.2.2
    change 3 ≤ i at hx
    omega
  · exfalso
    rw [if_neg h0, Nat.add_zero] at hU hShort
    have hg : 2 - t ≤ s := (Nat.le_mul_of_pos_left _ (by omega)).trans hShort
    have hQ2 : q = 2 := by omega
    have hD0 : D = 0 := by omega
    have hL4 : 4 ≤ L := by omega
    have hZ0 : Z = 0 := by omega
    have hZ2 : 2 ≤ attachments rows O 0 := by
      change (if (0 : Outside) ∈ U then 0 else 2 - attachments rows O 0) = 0 at hZ0
      rw [if_neg h0] at hZ0
      omega
    have hDis : Disjoint ({0} : Finset Outside) (leftRegular S) := by
      apply Finset.disjoint_left.mpr
      rintro j hj hj'
      have hNe := (mem_erase.mp (mem_sdiff.mp hj').1).1
      exact hNe (mem_singleton.mp hj)
    have hCount := zero_def_attachment_count rows O ({0} ∪ leftRegular S) d h.deficit hD0
    rw [sum_union hDis, sum_singleton] at hCount
    change attachments rows O 0 + L ≤ i at hCount
    omega

theorem small_old_budget {rows : Rows} {S : Finset Vertex} {d : Vertex → Nat}
    (h : GlobalSupport rows S d) (hSmall : (oldSelected S).card < 5) :
    let O := oldSelected S
    let D := oldDef O d
    let q := (chosenRegular S).card
    1 ≤ (usedChosen rows S).card + oldShort rows O (outsideSelected S) ∧
      D ≤ 1 ∧ (5 - q) + D ≤ leftContacts rows S ∧
      (∀ i ∈ O, (rows i).card ≤ 1 + d (oldVertex i)) ∧
      (∑ a ∈ A, attachments rows O a) ≤ q - 1 := by
  let O := oldSelected S
  let U := outsideSelected S
  let D := oldDef O d
  let q := (chosenRegular S).card
  let t := (usedChosen rows S).card
  let s := oldShort rows O U
  let σ := leftShort rows S
  let L := leftContacts rows S
  have hMin : 2 ≤ q := h.twoRegular
  obtain ⟨h0, _, hQ3⟩ := small_old_profile h hSmall
  change q ≤ 3 at hQ3
  change O.card < 5 at hSmall
  have hPos : 0 < 5 - O.card := by omega
  have hShort := count_omitted_shortage h
  change (5 - O.card) * (2 - (t + if (0 : Outside) ∈ U then 1 else 0)) ≤ s at hShort
  rw [if_pos h0] at hShort
  have hs : 2 - (t + 1) ≤ s := (Nat.le_mul_of_pos_left _ hPos).trans hShort
  have hB := B_price_bound h
  change D + q + t + s + σ + zeroShort rows S ≤ 4 at hB
  have hL := regular_contact_balance h
  have hQ := regular_left_count S
  change (leftRegular S).card + q = 4 at hQ
  change L + σ = 2 * (leftRegular S).card at hL
  have hD1 : D ≤ 1 := by omega
  have hLower : (5 - q) + D ≤ L := by omega
  have hRow (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 + d (oldVertex i) := by
    obtain ⟨hOpt, hv⟩ := old_defs_point rows O d h.deficit i hi
    change d (oldVertex i) ≤ D at hv
    unfold spokeDeficit at hOpt
    split at hOpt <;> (try split at hOpt) <;> omega
  have hDis : Disjoint (leftRegular S) A :=
    disjoint_sides.mono_left (fun j hj => mem_of_mem_erase (mem_sdiff.mp hj).1)
  have hAll : L + (∑ a ∈ A, attachments rows O a) ≤ O.card + D := by
    change (∑ j ∈ leftRegular S, attachments rows O j) + (∑ j ∈ A, attachments rows O j) ≤
      O.card + ∑ i ∈ O, d (oldVertex i)
    rw [← sum_union hDis, ← attachment_cut]
    calc
      _ ≤ ∑ i ∈ O, (1 + d (oldVertex i)) := sum_le_sum fun i hi =>
        (card_le_card inter_subset_left).trans (hRow i hi)
      _ = _ := by simp [sum_add_distrib]
  change 1 ≤ t + s ∧ D ≤ 1 ∧ (5 - q) + D ≤ L ∧
    (∀ i ∈ O, (rows i).card ≤ 1 + d (oldVertex i)) ∧ (∑ a ∈ A, attachments rows O a) ≤ q - 1
  exact ⟨by omega, hD1, hLower, hRow, by omega⟩

end Erdos151.Order67.RootCoverageGroup106
