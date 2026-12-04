import Order67RootCoverageGroup106Ambient
import Order67RootCoverageGroup106RootSignature

/-! Direct exclusion of the anchored profile with three chosen old highs,
two chosen regular highs, and chosen outside zero. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Rows Vertex neighbors spokeDeficit)
open RootCoverageGroup398 (oldVertex outsideVertex attachments attachment_cut B A regular disjoint_sides)

private theorem fullPrice {rows : Rows} {i : Nat} {U : Finset Outside}
    (h : AnchoredPattern i U rows) (hi : i ≤ 5) :
    let d := fun v => spokeDeficit (neighbors outside rows v).card
    oldDef (oldPrefix i) d + oldShort rows (oldPrefix i) U + outsideDef U d +
      outsideShort rows (oldPrefix i) U ≤ 4 := by
  have hp := h.price 5
  unfold prefixPrice at hp
  simp only [show oldPrefix 5 = univ by decide +kernel, Nat.min_eq_right hi, Nat.sub_eq_zero_of_le hi,
    Nat.add_zero] at hp
  have hE : (∑ v ∈ oldPrefix i, spokeDeficit (1 + (rows v).card)) =
      oldDef (oldPrefix i) (fun v => spokeDeficit (neighbors outside rows v).card) := by
    simp only [oldDef, degree_old]
  have hP : (∑ j ∈ univ \ U,
      (2 - (outsideCross U j + min (outsideCap j) (attachments rows (oldPrefix i) j)))) =
      outsideShort rows (oldPrefix i) U := by
    apply sum_congr rfl
    intro j _
    rw [Nat.min_eq_right (attachment_le rows h.degree (oldPrefix i) j)]
  rw [hE, hP] at hp
  simpa only [oldShort, outsideDef, degree_outside] using hp

private theorem small_deficit_width (w c : Nat) (h : spokeDeficit (1 + w) ≤ c) (hc : c ≤ 1) :
    w ≤ 1 + c := by
  unfold spokeDeficit at h
  split at h <;> (try split at h) <;> omega

theorem first_profile_signature {rows : Rows} (h : AnchoredPattern 3 (outsidePrefix 2 true) rows) :
    RootSignature rows := by
  let O := oldPrefix 3
  let C : Finset Old := univ \ O
  let U := outsidePrefix 2 true
  let Y := U ∩ regular
  let Q := regular \ U
  let T := Y.filter fun j => 0 < attachments rows univ j
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  let D := oldDef O d
  let s := oldShort rows O U
  let σ := ∑ j ∈ Q, (2 - attachments rows O j)
  let L := ∑ j ∈ Q, attachments rows O j
  let t := T.card
  have hO : O.card = 3 := by decide +kernel
  have hC : C.card = 2 := by decide +kernel
  have hU : U = {0, 1, 2} := by decide +kernel
  have hY : Y.card = 2 := by decide +kernel
  have hQ : Q.card = 2 := by decide +kernel
  have hB : U ∪ Q = B := by decide +kernel
  have hU0 : (0 : Outside) ∈ U := by decide +kernel
  have hQcap (j : Outside) (hj : j ∈ Q) : outsideCap j = 2 :=
    (show ∀ j ∈ Q, outsideCap j = 2 by decide +kernel) j hj
  have hPack := fullPrice h (by decide : 3 ≤ 5)
  change D + s + outsideDef U d + outsideShort rows O U ≤ 4 at hPack
  have hOutside : 2 + t ≤ outsideDef U d := by
    have hPoint (j : Outside) (hj : j ∈ Y) :
        d (outsideVertex j) = 1 + if 0 < attachments rows univ j then 1 else 0 := by
      have hjR := (mem_inter.mp hj).2
      have hCap := attachment_le rows h.degree univ j
      have hj0 := (mem_erase.mp hjR).1
      have hDeg : outsideDegree j = 3 := by rw [outsideDegree_eq, if_neg hj0, if_pos hjR]
      rw [outsideCap, hDeg] at hCap
      dsimp [d]
      rw [degree_outside, hDeg]
      by_cases hP : 0 < attachments rows univ j
      · rw [if_pos hP]
        exact degree_deficit_large (by omega)
      · rw [if_neg hP, show attachments rows univ j = 0 by omega]
        decide
    have hSum := sum_congr rfl hPoint
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, hY, ← sum_filter] at hSum
    simp only [sum_const, smul_eq_mul, Nat.mul_one] at hSum
    change (∑ j ∈ Y, d (outsideVertex j)) = 2 + t at hSum
    rw [← hSum]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _)
  have hShort : σ ≤ outsideShort rows O U := by
    change (∑ j ∈ Q, (2 - attachments rows O j)) ≤ _
    calc
      _ = ∑ j ∈ Q, (2 - (outsideCross U j + attachments rows O j)) := by
        apply sum_congr rfl
        intro j hj
        have hZR : ∀ j ∈ Q, outsideCross U j = 0 := by decide +kernel
        rw [hZR j hj, Nat.zero_add]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩) (fun _ _ _ => Nat.zero_le _)
  have hQbudget : D + s + t + σ ≤ 2 := by omega
  have hQlower : 4 ≤ L + σ := by
    change 4 ≤ (∑ j ∈ Q, attachments rows O j) + ∑ j ∈ Q, (2 - attachments rows O j)
    rw [← sum_add_distrib]
    simpa [hQ] using sum_le_sum (s := Q) (fun j _ => show
      2 ≤ attachments rows O j + (2 - attachments rows O j) by omega)
  have hInto (i : Old) : rows i ∩ U ⊆ insert 0 T := by
    intro j hj
    obtain ⟨hi, hu⟩ := mem_inter.mp hj
    by_cases hz : j = 0
    · exact mem_insert.mpr (Or.inl hz)
    · have hUreg : ∀ j ∈ U, j ≠ 0 → j ∈ regular := by decide +kernel
      have ht : j ∈ T := mem_filter.mpr ⟨mem_inter.mpr ⟨hu, hUreg j hu hz⟩,
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩
      exact mem_insert_of_mem ht
  have htZero : t = 0 → 2 ≤ s := by
    intro hZ
    have hT : T = ∅ := card_eq_zero.mp hZ
    change 2 ≤ ∑ i ∈ C, (2 - (rows i ∩ U).card)
    have hPoint (i : Old) : 1 ≤ 2 - (rows i ∩ U).card := by
      have hh := hInto i
      rw [hT, insert_empty_eq] at hh
      have hCard := card_le_card hh
      rw [card_singleton] at hCard
      omega
    simpa [hC] using sum_le_sum (s := C) (fun i _ => hPoint i)
  have htS : 1 ≤ t + s := by
    by_contra! hn
    have := htZero (by omega)
    omega
  have hD1 : D ≤ 1 := by omega
  have hWidth (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 + d (oldVertex i) := by
    have hb : d (oldVertex i) ≤ D := single_le_sum (f := fun j => d (oldVertex j))
      (fun _ _ => Nat.zero_le _) hi
    have he : d (oldVertex i) = spokeDeficit (1 + (rows i).card) := by simp [d, degree_old]
    exact small_deficit_width _ _ he.ge (hb.trans hD1)
  have hPoint (i : Old) (hi : i ∈ O) : (rows i ∩ Q).card ≤ 1 + d (oldVertex i) :=
    (card_le_card inter_subset_left).trans (hWidth i hi)
  have hSum : (∑ i ∈ O, (1 + d (oldVertex i))) = 3 + D := by simp [D, oldDef, sum_add_distrib, hO]
  have hCut : (∑ i ∈ O, (rows i ∩ Q).card) = L := attachment_cut rows O Q
  have hL : L ≤ 3 + D := by rw [← hCut, ← hSum]; exact sum_le_sum hPoint
  have hExact : L = 3 + D := by omega
  have hT1 : t = 1 := by
    by_contra! ht
    by_cases h0 : t = 0
    · have := htZero h0
      omega
    · omega
  have hS0 : s = 0 := by omega
  have hAllEq : (∑ i ∈ O, (rows i ∩ Q).card) = ∑ i ∈ O, (1 + d (oldVertex i)) := by
    rw [hCut, hSum, hExact]
  have hEach (i : Old) (hi : i ∈ O) : (rows i ∩ Q).card = 1 + d (oldVertex i) :=
    (sum_eq_sum_iff_of_le hPoint).mp hAllEq i hi
  have hChosen (i : Old) (hi : i ∈ O) : rows i ⊆ Q := by
    have he : rows i ∩ Q = rows i := eq_of_subset_of_card_le inter_subset_left (by
      rw [hEach i hi]; exact hWidth i hi)
    rw [← he]
    exact inter_subset_right
  obtain ⟨j, hj⟩ := card_eq_one.mp hT1
  have hjT : j ∈ T := hj.symm ▸ mem_singleton_self j
  have hjY : j ∈ Y := (mem_filter.mp hjT).1
  have hjR : j ∈ regular := (mem_inter.mp hjY).2
  have hjU : j ∈ U := (mem_inter.mp hjY).1
  have hj0 : j ≠ 0 := (mem_erase.mp hjR).1
  have hOmitted (i : Old) (hi : i ∈ C) : rows i ∩ U = {0, j} := by
    have hs : 2 - (rows i ∩ U).card ≤ s := single_le_sum (f := fun j => 2 - (rows j ∩ U).card)
      (fun _ _ => Nat.zero_le _) hi
    have hh := hInto i
    rw [hj] at hh
    have hc : ({0, j} : Finset Outside).card = 2 := by rw [card_insert_of_notMem (by simpa using hj0.symm), card_singleton]
    exact eq_of_subset_of_card_le hh (by rw [hc]; omega)
  have hOmB (i : Old) (hi : i ∈ C) : rows i ⊆ B := by
    have hjRow : j ∈ rows i := (mem_inter.mp ((hOmitted i hi).symm ▸ mem_insert_of_mem (mem_singleton_self j))).1
    rcases outsideSupportKind (rows i) (h.independent i) with hB | ha
    · exact hB
    · have hn : j ∉ insert (0 : Outside) A := fun hm => (mem_insert.mp hm).elim hj0
        (Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hjR))
      exact (hn (ha hjRow)).elim
  have hAttQuniv : (∑ i : Old, (rows i ∩ Q).card) ≤ 4 := by
    rw [attachment_cut]
    calc
      _ ≤ ∑ _ ∈ Q, (2 : Nat) := by
        exact sum_le_sum fun k hk => (hQcap k hk) ▸ attachment_le rows h.degree univ k
      _ = _ := by simp [hQ]
  have hOmWidth (i : Old) (hi : i ∈ C) : (rows i).card ≤ 3 := by
    have hNi : i ∉ O := (mem_sdiff.mp hi).2
    have hAllow : L + (rows i ∩ Q).card ≤ 4 := by
      have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => (rows i ∩ Q).card)
        (subset_univ (insert i O)) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hNi, hCut] at hh
      omega
    have hAll : rows i ⊆ U ∪ Q := by rw [hB]; exact hOmB i hi
    have hCard : (rows i).card ≤ (rows i ∩ U).card + (rows i ∩ Q).card := by
      have he : (rows i ∩ (U ∪ Q)) = rows i := inter_eq_left.mpr hAll
      calc
        _ = (rows i ∩ (U ∪ Q)).card := congrArg card he.symm
        _ = ((rows i ∩ U) ∪ (rows i ∩ Q)).card := by rw [inter_union_distrib_left]
        _ ≤ _ := card_union_le _ _
    rw [hOmitted i hi, card_insert_of_notMem (by simpa using hj0.symm), card_singleton] at hCard
    omega
  have h0C (i : Old) (hi : i ∈ C) : (0 : Outside) ∈ rows i :=
    (mem_inter.mp ((hOmitted i hi).symm ▸ mem_insert_self 0 ({j} : Finset Outside))).1
  have hHas0 : univ.filter (fun i : Old => (0 : Outside) ∈ rows i) = C := by
    ext i
    constructor
    · intro hi
      refine mem_sdiff.mpr ⟨mem_univ _, fun hOi => ?_⟩
      exact (mem_sdiff.mp (hChosen i hOi (mem_filter.mp hi).2)).2 hU0
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _, h0C i hi⟩
  have hTouchedQ : Q ⊆ touched rows O := by
    intro k hk
    refine mem_filter.mpr ⟨(mem_sdiff.mp hk).1, ?_⟩
    by_contra! hNo
    have hRest : (∑ a ∈ Q.erase k, attachments rows O a) ≤ 2 := by
      calc
        _ ≤ ∑ _ ∈ Q.erase k, (2 : Nat) := by
          exact sum_le_sum fun a ha => (hQcap a (mem_of_mem_erase ha)) ▸ attachment_le rows h.degree O a
        _ = _ := by simp [card_erase_of_mem hk, hQ]
    have hh := sum_erase_add Q (attachments rows O) hk
    change (∑ a ∈ Q.erase k, attachments rows O a) + attachments rows O k = L at hh
    omega
  have hAllB (i : Old) : rows i ⊆ B := by
    by_cases hi : i ∈ O
    · exact (hChosen i hi).trans (fun k hk => mem_of_mem_erase ((mem_sdiff.mp hk).1))
    · exact hOmB i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ O
    · have := card_le_card (hChosen i hi)
      omega
    · exact hOmWidth i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
  · intro i
    by_cases hi : i ∈ O
    · have hPos : (rows i ∩ Q).Nonempty := card_pos.mp (by rw [hEach i hi]; omega)
      obtain ⟨k, hk⟩ := hPos
      exact ⟨k, mem_inter.mpr ⟨(mem_inter.mp hk).1, (mem_sdiff.mp (mem_inter.mp hk).2).1⟩⟩
    · have hiC : i ∈ C := mem_sdiff.mpr ⟨mem_univ _, hi⟩
      have hjRow : j ∈ rows i := (mem_inter.mp ((hOmitted i hiC).symm ▸ mem_insert_of_mem (mem_singleton_self j))).1
      exact ⟨j, mem_inter.mpr ⟨hjRow, hjR⟩⟩
  · intro k hk
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      Finset.disjoint_left.mp disjoint_sides (hAllB i (mem_filter.mp hi).2) hk
  · change (univ.filter (fun i : Old => (0 : Outside) ∈ rows i)).card = 2
    rw [hHas0, hC]
  · have hJ : j ∈ touched rows univ := mem_filter.mpr ⟨hjR, (mem_filter.mp hjT).2⟩
    have hSub : insert j Q ⊆ touched rows univ := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact hJ
      · have hp := (mem_filter.mp (hTouchedQ hk)).2
        have hLe := card_le_card (filter_subset_filter (fun i : Old => k ∈ rows i) (subset_univ O))
        change attachments rows O k ≤ attachments rows univ k at hLe
        exact mem_filter.mpr ⟨(mem_sdiff.mp hk).1, hp.trans_le hLe⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hjU), hQ] at hh
    exact hh
  · intro O' h3 h0
    have hSub : O' ⊆ O := by
      intro i hi
      by_contra hNo
      have h0i := h0C i (mem_sdiff.mpr ⟨mem_univ _, hNo⟩)
      have hPos : 0 < attachments rows O' 0 := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h0i⟩⟩
      omega
    have hEq : O' = O := eq_of_subset_of_card_le hSub (by omega)
    rw [hEq, ← hQ]
    exact card_le_card hTouchedQ

theorem no_first_profile {n : Nat} {G : SimpleGraph (Fin n)} {K : Finset (Fin n)}
    (R : Reindexed G K) (hi : R.i = 3) (hq : R.q = 2) (he : R.e = true) : False := by
  have h : AnchoredPattern 3 (outsidePrefix 2 true) R.rows := by simpa only [hi, hq, he] using R.pattern
  exact no_ambient_root_signature R.ambient R.bounds (first_profile_signature h) R.rootGrade

end Erdos151.Order67.RootCoverageGroup106
