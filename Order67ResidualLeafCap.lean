import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Local restrictions on omitted highs in a width-seven row at a `(10,7)` high. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The graph data and exact inequalities used from a `T` XII after
projecting its terminal to the chosen highs. `V` is the six-leaf set and
`W` is the remaining high set. -/
structure SixLeafTenSevenRow (G : SimpleGraph (Fin n))
    (V W S : Finset (Fin n)) (center : Fin n) : Prop where
  subset : S ⊆ V ∪ W
  independent : G.IsIndepSet S
  center_out : center ∉ S
  width : S.card = 7
  leaf_rank : (S ∩ V).card = 4 ∨ (S ∩ V).card = 5
  raw : (∑ y ∈ S, (10 - bareDegree G y)) +
    (∑ y ∈ ((V ∪ W) \ S).erase center, (bareContacts G S y - 2)) ≤ 5
  marked : (∑ y ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) y)) +
    (∑ y ∈ ((V ∪ W) \ S).erase center, (2 - bareContacts G S y)) ≤ 6

private theorem residual_bare_symm {v w : Fin n} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨z, hzw, hzv⟩ => h.2 ⟨z, hzv, hzw⟩⟩

private theorem residual_bare_contacts_mono {S H : Finset (Fin n)} {v : Fin n} (hSH : S ⊆ H) :
    bareContacts G S v ≤ bareContacts G H v := by
  classical
  exact card_le_card (filter_subset_filter (Bare G v) hSH)

private theorem chosen_leaf_count_le_grade_deficit {V S : Finset (Fin n)}
    (hLeaf : ∀ v ∈ V, bareDegree G v = 9) :
    (S ∩ V).card ≤ ∑ v ∈ S, (10 - bareDegree G v) := by
  calc
    _ = ∑ _v ∈ S ∩ V, (1 : Nat) := by simp
    _ = ∑ v ∈ S ∩ V, (10 - bareDegree G v) := by
      apply sum_congr rfl
      intro v hv
      rw [hLeaf v (mem_inter.mp hv).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _)

private theorem chosen_nonmark_count_le_deficit {V W S : Finset (Fin n)}
    (hSub : S ⊆ V ∪ W) (hLow : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7) :
    (S \ V).card ≤ ∑ v ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) v) := by
  calc
    _ = ∑ _v ∈ S \ V, (1 : Nat) := by simp
    _ ≤ ∑ v ∈ S \ V, (8 - bareContacts G (univ \ (V ∪ W)) v) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hvS, hvV⟩ := mem_sdiff.mp hv
      have hvW := (mem_union.mp (hSub hvS)).resolve_left hvV
      have hSeven := hLow v hvW
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)

private theorem omitted_leaf_count_le_shortage {V W S : Finset (Fin n)}
    (hSub : S ⊆ V ∪ W) (hLeaf : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1) :
    (V \ S).card ≤ ∑ v ∈ V \ S, (2 - bareContacts G S v) := by
  calc
    _ = ∑ _v ∈ V \ S, (1 : Nat) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      have hOne := (residual_bare_contacts_mono hSub (v := v)).trans
        (hLeaf v (mem_sdiff.mp hv).1).le
      omega

private theorem omitted_leaves_are_noncenter {V W S : Finset (Fin n)} {x : Fin n}
    (hVW : Disjoint V W) (hx : x ∈ W) : V \ S ⊆ ((V ∪ W) \ S).erase x := by
  intro v hv
  obtain ⟨hvV, hvS⟩ := mem_sdiff.mp hv
  have hne : v ≠ x := fun he => (disjoint_left.mp hVW) hvV (he.symm ▸ hx)
  exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_union_left _ hvV, hvS⟩⟩

/-- The raw budget and the selected-nonmark and omitted-leaf charges
force four or five leaves in a width-seven row. -/
theorem six_leaf_ten_seven_rank_of_budgets {V W S : Finset (Fin n)} {x : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hx : x ∈ W)
    (hSub : S ⊆ V ∪ W) (hWidth : S.card = 7)
    (hLeafGrade : ∀ v ∈ V, bareDegree G v = 9)
    (hLeafDegree : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7)
    (hRaw : (∑ y ∈ S, (10 - bareDegree G y)) +
      (∑ y ∈ ((V ∪ W) \ S).erase x, (bareContacts G S y - 2)) ≤ 5)
    (hMarked : (∑ y ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) y)) +
      (∑ y ∈ ((V ∪ W) \ S).erase x, (2 - bareContacts G S y)) ≤ 6) :
    (S ∩ V).card = 4 ∨ (S ∩ V).card = 5 := by
  have hChosenLeaves := chosen_leaf_count_le_grade_deficit (S := S) hLeafGrade
  have hChosenOthers := chosen_nonmark_count_le_deficit hSub hNonmark
  have hOmittedLeaves := omitted_leaf_count_le_shortage hSub hLeafDegree
  have hOmitted := sum_le_sum_of_subset_of_nonneg (f := fun y => 2 - bareContacts G S y)
    (omitted_leaves_are_noncenter (S := S) hVW hx) (fun _ _ _ => Nat.zero_le _)
  have hSelected := card_inter_add_card_sdiff S V
  have hLeaf := card_sdiff_add_card_inter V S
  rw [inter_comm V S] at hLeaf
  omega

/-- A nonmark with at most five low spokes cannot be selected in a
four-leaf row. Its deficit and the two compulsory omitted-leaf shortages,
together with the two other nonmark deficits, exceed six. -/
theorem six_leaf_ten_seven_four_leaf_excludes_five_spoke_high {V W S : Finset (Fin n)}
    {x y : Fin n} (hV : V.card = 6) (hVW : Disjoint V W) (hx : x ∈ W)
    (hRow : SixLeafTenSevenRow G V W S x) (hFour : (S ∩ V).card = 4)
    (hyW : y ∈ W) (hLow : bareContacts G (univ \ (V ∪ W)) y ≤ 5)
    (hLeaf : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7) : y ∉ S := by
  intro hyS
  let B := S \ V
  let cost := fun v => 8 - bareContacts G (univ \ (V ∪ W)) v
  have hyB : y ∈ B := mem_sdiff.mpr ⟨hyS, fun hyV => (disjoint_left.mp hVW) hyV hyW⟩
  have hCount := card_inter_add_card_sdiff S V
  have hWidth := hRow.width
  have hB : B.card = 3 := by
    change (S ∩ V).card + B.card = S.card at hCount
    omega
  have hOther : (B.erase y).card = 2 := by rw [card_erase_of_mem hyB, hB]
  have hOtherCost : 2 ≤ ∑ z ∈ B.erase y, cost z := by
    calc
      _ = ∑ _z ∈ B.erase y, (1 : Nat) := by simp [hOther]
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hzS, hzV⟩ := mem_sdiff.mp (mem_of_mem_erase hz)
        have hzW := (mem_union.mp (hRow.subset hzS)).resolve_left hzV
        have hSeven := hNonmark z hzW
        change 1 ≤ 8 - bareContacts G (univ \ (V ∪ W)) z
        omega
  have hSplit := sum_erase_add B cost hyB
  have hDeficit := sum_le_sum_of_subset_of_nonneg (f := cost)
    (show B ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hLeafCount := card_inter_add_card_sdiff V S
  rw [inter_comm, hFour, hV] at hLeafCount
  have hLeafShortage := omitted_leaf_count_le_shortage hRow.subset hLeaf
  have hShortage := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
    (omitted_leaves_are_noncenter (S := S) hVW hx) (fun _ _ _ => Nat.zero_le _)
  have hMarked := hRow.marked
  change (∑ z ∈ S, cost z) + (∑ z ∈ ((V ∪ W) \ S).erase x, (2 - bareContacts G S z)) ≤ 6
    at hMarked
  change bareContacts G (univ \ (V ∪ W)) y ≤ 5 at hLow
  have hyCost : 3 ≤ cost y := by dsimp [cost]; omega
  omega

/-- A row spending at least five selected deficits must give every omitted
leaf a crossing. With no bare leaf pair that crossing comes from a chosen
nonmark. This applies to the five-leaf `D+E` row. -/
theorem six_leaf_ten_seven_five_deficit_forces_omitted_leaf_mate {V W S : Finset (Fin n)}
    {x v : Fin n} (hVW : Disjoint V W) (hx : x ∈ W)
    (hRow : SixLeafTenSevenRow G V W S x) (hv : v ∈ V \ S)
    (hNoPair : ∀ a ∈ V, ∀ b ∈ V, ¬ Bare G a b)
    (hSpent : 5 ≤ ∑ z ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) z)) :
    ∃ y ∈ S ∩ W, Bare G v y := by
  classical
  have hvOut := omitted_leaves_are_noncenter hVW hx hv
  have hShortage := single_le_sum (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) hvOut
  have hMarked := hRow.marked
  have hPositive : 0 < (S.filter (Bare G v)).card := by
    change 0 < bareContacts G S v
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hPositive
  obtain ⟨hyS, hyBare⟩ := mem_filter.mp hy
  have hyW := (mem_union.mp (hRow.subset hyS)).resolve_left
    (fun hyV => hNoPair v (mem_sdiff.mp hv).1 y hyV hyBare)
  exact ⟨y, mem_inter.mpr ⟨hyS, hyW⟩, hyBare⟩

/-- Five attached leaves would force a four-leaf row with exactly three of
those mates selected, using the single available raw excess. Its two
omitted leaves would then have zero contacts and exceed the marked cap. -/
theorem six_leaf_ten_seven_other_high_leaf_mate_cap {V W S : Finset (Fin n)} {center w : Fin n}
    (hV : V.card = 6) (hDisj : Disjoint V W) (hCenter : center ∈ W)
    (hw : w ∈ W) (hwne : w ≠ center)
    (hRow : SixLeafTenSevenRow G V W S center)
    (hLeafGrade : ∀ v ∈ V, bareDegree G v = 9)
    (hLeafDegree : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7) :
    bareContacts G V w ≤ 4 := by
  classical
  by_contra! hMany
  let B := V.filter (Bare G w)
  have hManyB : 4 < B.card := hMany
  have hChosen := hRow.leaf_rank
  have hUnionCap := card_le_card
    (union_subset (filter_subset _ _) inter_subset_right : B ∪ (S ∩ V) ⊆ V)
  have hUnionCount := card_union_add_card_inter B (S ∩ V)
  have hIntoS : B ∩ (S ∩ V) ⊆ S.filter (Bare G w) := by
    intro v hv
    obtain ⟨hvB, hvSV⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp hvSV).1, (mem_filter.mp hvB).2⟩
  have hCrossCount : (B ∩ (S ∩ V)).card ≤ bareContacts G S w := card_le_card hIntoS
  have hContactLower : (S ∩ V).card + B.card ≤ 6 + bareContacts G S w := by omega
  have hwOut : w ∉ S := by
    intro hwS
    have hEmpty : S.filter (Bare G w) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun z hz hBare => hRow.independent hwS hz hBare.1.ne hBare.1
    have hZero : bareContacts G S w = 0 := card_eq_zero.mpr hEmpty
    omega
  have hwAvail : w ∈ ((V ∪ W) \ S).erase center :=
    mem_erase.mpr ⟨hwne, mem_sdiff.mpr ⟨mem_union_right _ hw, hwOut⟩⟩
  have hExcess := single_le_sum (f := fun y => bareContacts G S y - 2)
    (fun _ _ => Nat.zero_le _) hwAvail
  have hGrade := chosen_leaf_count_le_grade_deficit hLeafGrade (S := S)
  have hRaw := hRow.raw
  have hFour : (S ∩ V).card = 4 := by omega
  have hFiveB : B.card = 5 := by omega
  have hThree : bareContacts G S w = 3 := by omega
  have hVomit : (V \ S).card = 2 := by
    have h := card_inter_add_card_sdiff V S
    rw [inter_comm, hFour, hV] at h
    omega
  have hBOmitSub : B \ S ⊆ V \ S := by
    intro v hv
    obtain ⟨hvB, hvS⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_filter.mp hvB).1, hvS⟩
  have hBChosen : (B ∩ S).card ≤ 3 := by
    have hSub : B ∩ S ⊆ S.filter (Bare G w) := by
      intro v hv
      obtain ⟨hvB, hvS⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨hvS, (mem_filter.mp hvB).2⟩
    exact (card_le_card hSub).trans hThree.le
  have hBOmitCard := card_inter_add_card_sdiff B S
  have hBothOmitted : B \ S = V \ S := eq_of_subset_of_card_le hBOmitSub (by omega)
  have hZero (v : Fin n) (hv : v ∈ V \ S) : bareContacts G S v = 0 := by
    have hvB : v ∈ B := (mem_sdiff.mp (hBothOmitted.symm ▸ hv)).1
    have hvAdj := residual_bare_symm (mem_filter.mp hvB).2
    have hFull : ((V ∪ W).filter (Bare G v)).card = 1 := hLeafDegree v (mem_sdiff.mp hv).1
    have hUnique : ({w} : Finset (Fin n)) = (V ∪ W).filter (Bare G v) := by
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_union_right _ hw, hvAdj⟩)
      · rw [hFull, card_singleton]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro a ha hAdj
    have hmem : a ∈ (V ∪ W).filter (Bare G v) := mem_filter.mpr ⟨hRow.subset ha, hAdj⟩
    rw [← hUnique, mem_singleton] at hmem
    exact hwOut (hmem ▸ ha)
  have hLeafShortage : (∑ v ∈ V \ S, (2 - bareContacts G S v)) = 4 := by
    calc
      _ = ∑ _v ∈ V \ S, (2 : Nat) := by
        apply sum_congr rfl
        intro v hv
        rw [hZero v hv, Nat.sub_zero]
      _ = 4 := by simp [hVomit]
  have hOmitted := omitted_leaves_are_noncenter (S := S) hDisj hCenter
  have hShortage := sum_le_sum_of_subset_of_nonneg (f := fun v => 2 - bareContacts G S v)
    hOmitted (fun _ _ _ => Nat.zero_le _)
  have hDeficit := chosen_nonmark_count_le_deficit hRow.subset hNonmark
  have hCount := card_inter_add_card_sdiff S V
  have hWidth := hRow.width
  have hMarked := hRow.marked
  omega

/-- With three residual highs, some residual high occurs in a `T` row.
Otherwise retention removes every residual-to-`T` edge. The three omitted
residual highs then share at most four leaf crossings, costing at least two
shortages in addition to the five compulsory marked units. -/
theorem six_leaf_ten_seven_some_residual_chosen {V T U : Finset (Fin n)}
    (rows : Fin n → Finset (Fin n))
    (hV : V.card = 6) (hU : 3 ≤ U.card) (hT : T.Nonempty)
    (hVDisj : Disjoint V (T ∪ U)) (hTU : Disjoint T U)
    (hRows : ∀ x ∈ T, SixLeafTenSevenRow G V (T ∪ U) (rows x) x)
    (hRetain : ∀ x ∈ T, ∀ y ∈ U, Bare G x y → y ∈ rows x)
    (hFive : ∀ x ∈ T, (rows x ∩ V).card = 5 → 2 ≤ (rows x ∩ U).card)
    (hLeafDegree : ∀ v ∈ V, bareContacts G (V ∪ (T ∪ U)) v = 1)
    (hNonmark : ∀ v ∈ T ∪ U, bareContacts G (univ \ (V ∪ (T ∪ U))) v ≤ 7) :
    ∃ x ∈ T, ∃ y ∈ U, y ∈ rows x := by
  classical
  by_contra! hNone
  obtain ⟨x, hx⟩ := hT
  let S := rows x
  let H := V ∪ (T ∪ U)
  let outside := (H \ S).erase x
  have hRow : SixLeafTenSevenRow G V (T ∪ U) S x := hRows x hx
  have hNoU : ∀ y ∈ U, y ∉ S := hNone x hx
  have hFour : (S ∩ V).card = 4 := by
    rcases hRow.leaf_rank with hFour | hFiveCount
    · exact hFour
    · have hEmpty : S ∩ U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hNoU y (mem_inter.mp hy).2 (mem_inter.mp hy).1
      have hNum := hFive x hx hFiveCount
      change 2 ≤ (S ∩ U).card at hNum
      simp [hEmpty] at hNum
  have hTNoU : ∀ y ∈ T, bareContacts G U y = 0 := by
    intro y hy
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun z hz hAdj => hNone y hy z hz (hRetain y hy z hz hAdj)
  have hChosenT : S \ V ⊆ T := by
    intro y hy
    obtain ⟨hyS, hyV⟩ := mem_sdiff.mp hy
    have hyT := (mem_union.mp (hRow.subset hyS)).resolve_left hyV
    exact (mem_union.mp hyT).resolve_right (fun hyU => hNoU y hyU hyS)
  have hCross : (∑ y ∈ U, bareContacts G S y) ≤ 4 := by
    rw [sum_bareContacts_comm]
    have hChosenLeaf : (∑ y ∈ S ∩ V, bareContacts G U y) ≤ 4 := by
      calc
        _ ≤ ∑ _y ∈ S ∩ V, (1 : Nat) := by
          apply sum_le_sum
          intro y hy
          rw [← hLeafDegree y (mem_inter.mp hy).2]
          exact residual_bare_contacts_mono (subset_union_right.trans subset_union_right)
        _ = 4 := by simp [hFour]
    have hChosenOther : (∑ y ∈ S \ V, bareContacts G U y) = 0 :=
      sum_eq_zero (fun y hy => hTNoU y (hChosenT hy))
    have hSplit := sum_sdiff (f := bareContacts G U)
      (show S ∩ V ⊆ S from inter_subset_left)
    rw [sdiff_inter_self_left, hChosenOther] at hSplit
    omega
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  have hUCost : 2 ≤ ∑ y ∈ U, (2 - bareContacts G S y) := by omega
  have hOmitCount : (V \ S).card = 2 := by
    have hCount := card_inter_add_card_sdiff V S
    rw [inter_comm, hFour, hV] at hCount
    omega
  have hLeafCost : 2 ≤ ∑ y ∈ V \ S, (2 - bareContacts G S y) := by
    simpa only [hOmitCount] using omitted_leaf_count_le_shortage hRow.subset hLeafDegree
  have hDisj : Disjoint (V \ S) U := hVDisj.mono sdiff_subset subset_union_right
  have hOmitSub : V \ S ⊆ outside := by
    intro y hy
    obtain ⟨hyV, hyS⟩ := mem_sdiff.mp hy
    have hne : y ≠ x := fun he => (disjoint_left.mp hVDisj) hyV (mem_union_left _ (he.symm ▸ hx))
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_union_left _ hyV, hyS⟩⟩
  have hUSub : U ⊆ outside := by
    intro y hyU
    have hne : y ≠ x := fun he => (disjoint_left.mp hTU) hx (he ▸ hyU)
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_union_right _ (mem_union_right _ hyU), hNoU y hyU⟩⟩
  have hShortages := sum_le_sum_of_subset_of_nonneg (f := fun y => 2 - bareContacts G S y)
    (union_subset hOmitSub hUSub) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDisj] at hShortages
  have hSelected := chosen_nonmark_count_le_deficit hRow.subset hNonmark
  have hCount := card_inter_add_card_sdiff S V
  have hWidth := hRow.width
  have hMarked := hRow.marked
  change _ + (∑ y ∈ outside, (2 - bareContacts G S y)) ≤ 6 at hMarked
  omega

/-- The four-leaf and five-leaf ranks each spend at least five marked units
on selected deficits and the omitted leaves. Any omitted noncenter nonmark
shortage, even measured against all highs, must fit into the one remaining unit. -/
theorem six_leaf_ten_seven_omitted_nonmark_shortage_cap {V W S Q : Finset (Fin n)} {x : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hx : x ∈ W)
    (hRow : SixLeafTenSevenRow G V W S x)
    (hQW : Q ⊆ W) (hxQ : x ∉ Q) (hQS : Disjoint Q S)
    (hLeaf : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7)
    (hFiveDeficit : (S ∩ V).card = 5 →
      4 ≤ ∑ v ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) v)) :
    (∑ y ∈ Q, (2 - bareContacts G (V ∪ W) y)) ≤ 1 := by
  have hVSub : V \ S ⊆ ((V ∪ W) \ S).erase x := by
    intro v hv
    obtain ⟨hvV, hvS⟩ := mem_sdiff.mp hv
    have hvNe : v ≠ x := fun e => (disjoint_left.mp hVW) hvV (e.symm ▸ hx)
    exact mem_erase.mpr ⟨hvNe, mem_sdiff.mpr ⟨mem_union_left _ hvV, hvS⟩⟩
  have hQSub : Q ⊆ ((V ∪ W) \ S).erase x := by
    intro y hy
    have hyNe : y ≠ x := fun e => hxQ (e ▸ hy)
    exact mem_erase.mpr ⟨hyNe, mem_sdiff.mpr
      ⟨mem_union_right _ (hQW hy), fun h => (disjoint_left.mp hQS) hy h⟩⟩
  have hDisj : Disjoint (V \ S) Q := hVW.mono sdiff_subset hQW
  have hShortages := sum_le_sum_of_subset_of_nonneg (f := fun y => 2 - bareContacts G S y)
    (union_subset hVSub hQSub) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDisj] at hShortages
  have hFull : (∑ y ∈ Q, (2 - bareContacts G (V ∪ W) y)) ≤
      ∑ y ∈ Q, (2 - bareContacts G S y) := by
    apply sum_le_sum
    intro y _
    have hMono := residual_bare_contacts_mono (G := G) hRow.subset (v := y)
    omega
  have hLeaves := omitted_leaf_count_le_shortage hRow.subset hLeaf
  have hOmit := card_inter_add_card_sdiff V S
  rw [inter_comm, hV] at hOmit
  have hChosen := card_inter_add_card_sdiff S V
  rw [hRow.width] at hChosen
  have hDeficit := chosen_nonmark_count_le_deficit hRow.subset hNonmark
  have hMarked := hRow.marked
  rcases hRow.leaf_rank with hFour | hFive
  · omega
  · have hExtra := hFiveDeficit hFive
    omega

/-- If selectable residual highs have degree at least two, none of the
residual highs has degree zero and at most one has degree at most one.
A single `T` terminal witnesses the constraint. -/
theorem six_leaf_ten_seven_small_residual_degree_bounds {V W S U : Finset (Fin n)} {x : Fin n}
    (hV : V.card = 6) (hVW : Disjoint V W) (hx : x ∈ W)
    (hRow : SixLeafTenSevenRow G V W S x)
    (hUW : U ⊆ W) (hxU : x ∉ U)
    (hSelectable : ∀ y ∈ U, y ∈ S → 2 ≤ bareContacts G (V ∪ W) y)
    (hLeaf : ∀ v ∈ V, bareContacts G (V ∪ W) v = 1)
    (hNonmark : ∀ v ∈ W, bareContacts G (univ \ (V ∪ W)) v ≤ 7)
    (hFiveDeficit : (S ∩ V).card = 5 →
      4 ≤ ∑ v ∈ S, (8 - bareContacts G (univ \ (V ∪ W)) v)) :
    (∀ y ∈ U, 1 ≤ bareContacts G (V ∪ W) y) ∧
      (U.filter fun y => bareContacts G (V ∪ W) y ≤ 1).card ≤ 1 := by
  let Q := U.filter fun y => bareContacts G (V ∪ W) y ≤ 1
  have hCost := six_leaf_ten_seven_omitted_nonmark_shortage_cap hV hVW hx hRow
    (Q := Q) ((filter_subset _ _).trans hUW) (fun h => hxU (mem_filter.mp h).1)
    (disjoint_left.mpr fun y hy hyS => by
      obtain ⟨hyU, hLow⟩ := mem_filter.mp hy
      have hCount := hSelectable y hyU hyS
      omega) hLeaf hNonmark hFiveDeficit
  constructor
  · intro y hyU
    by_contra! hTooLow
    have hyQ : y ∈ Q := mem_filter.mpr ⟨hyU, by omega⟩
    have hSingle := single_le_sum (f := fun z => 2 - bareContacts G (V ∪ W) z)
      (fun _ _ => Nat.zero_le _) hyQ
    omega
  · calc
      Q.card = ∑ _y ∈ Q, (1 : Nat) := by simp
      _ ≤ ∑ y ∈ Q, (2 - bareContacts G (V ∪ W) y) := by
        apply sum_le_sum
        intro y hy
        have hLow := (mem_filter.mp hy).2
        omega
      _ ≤ 1 := hCost

open Classical in
/-- When every leaf has a terminal retaining its old mate and choosing at
least three leaves, no high can have more than three leaf mates. This
applies when at most three `(10,7)` vertices make the leaf XI unavailable. -/
theorem six_leaf_mate_cap_from_leaf_rows {V : Finset (Fin n)}
    (rows : Fin n → Finset (Fin n)) (hV : V.card = 6)
    (hInd : ∀ v ∈ V, G.IsIndepSet (rows v))
    (hCount : ∀ v ∈ V, 3 ≤ (rows v ∩ V).card)
    (hRetain : ∀ v ∈ V, ∀ w, Bare G v w → w ∈ rows v)
    (w : Fin n) : bareContacts G V w ≤ 3 := by
  let mates := V.filter (Bare G w)
  by_contra! hMany
  change 3 < mates.card at hMany
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < mates.card)
  obtain ⟨hvV, hwv⟩ := mem_filter.mp hv
  have hw := hRetain v hvV w (residual_bare_symm hwv)
  have hDisjoint : Disjoint (rows v ∩ V) mates := by
    apply Finset.disjoint_left.mpr
    intro y hy hm
    have hBare := (mem_filter.mp hm).2
    exact hInd v hvV hw (mem_inter.mp hy).1 hBare.1.ne hBare.1
  have hBound := card_le_card
    (union_subset inter_subset_right (filter_subset _ _) : (rows v ∩ V) ∪ mates ⊆ V)
  rw [card_union_of_disjoint hDisjoint, hV] at hBound
  have hThree := hCount v hvV
  omega

end Erdos151.Order67
