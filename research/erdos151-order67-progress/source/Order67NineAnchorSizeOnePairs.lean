import Order67TenAnchorSizeTwoPairs

/-! Two ordinary uniques constrain the residue untouched by a small private group. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem nine_anchor_two_uniques_cross_of_small_size {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (ha : a ∈ I) (hP : (privateGroup (G := G) I a).card = 1 ∨ (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let p := (privateGroup (G := G) I a).card
    (residue (G := G) I).card - (if p = 1 then 17 else 10) ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  let P := privateGroup (G := G) I a
  change P.card = 1 ∨ P.card = 2 at hP
  change (residue (G := G) I).card - (if P.card = 1 then 17 else 10) ≤ _
  let T := tenAnchorUntouched G I P
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  let W := T \ (({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C))
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hyT : y ∈ T := ten_anchor_unique_is_untouched hy
  have hxy := two_uniques_adjacent hLocal ha hx hy hne
  have hNonbare : ¬ Bare G x y := fun h =>
    h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hReverse : ¬ Bare G y x := fun h =>
    h.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩
  have hInd (J : Finset (Fin 67)) (hJT : J ⊆ T) (hJ : G.IsIndepSet J) : J.card + P.card ≤ 5 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJT hJ
    change P.card + J.card + I.card ≤ 14 at h
    omega
  have hB : B.card + P.card ≤ 4 := by
    have hxB : x ∉ B := fun h => hReverse (mem_filter.mp h).2
    have hi : G.IsIndepSet (insert x B : Finset (Fin 67)) := by
      rw [coe_insert]
      exact (bareNeighbors_independent G T y).insert (fun z hz _ =>
        ⟨fun h => (mem_filter.mp hz).2.2 ⟨x, hxy, h⟩,
          fun h => (mem_filter.mp hz).2.2 ⟨x, hxy, h.symm⟩⟩)
    have h := hInd _ (insert_subset hxT (filter_subset _ _)) hi
    rw [card_insert_of_notMem hxB] at h
    omega
  have hC := common_set_independent hG (T := T) hxy
  have hSide (u : Fin 67) (hu : u = x ∨ u = y) : (T.filter (Bare G u)).card + C.card + P.card ≤ 5 := by
    let D := T.filter (Bare G u)
    have hContact (v : Fin 67) (hv : v ∈ C) : G.Adj u v := by
      obtain ⟨_, hvx, hvy⟩ := mem_filter.mp hv
      rcases hu with rfl | rfl <;> assumption
    have hNoAdj (p : Fin 67) (hp : p ∈ D) (r : Fin 67) (hr : r ∈ C) : ¬ G.Adj p r :=
      fun h => (mem_filter.mp hp).2.2 ⟨r, (hContact r hr).symm, h.symm⟩
    have hDis : Disjoint D C := by
      apply Finset.disjoint_left.mpr
      intro z hz hzc
      obtain ⟨_, hzx, hzy⟩ := mem_filter.mp hzc
      rcases hu with rfl | rfl
      · exact (mem_filter.mp hz).2.2 ⟨y, hxy.symm, hzy⟩
      · exact (mem_filter.mp hz).2.2 ⟨x, hxy, hzx⟩
    have hDC : G.IsIndepSet (D ∪ C : Finset (Fin 67)) := by
      intro p hp r hr hne hpr
      rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hr with hr | hr
      · exact bareNeighbors_independent G T u hp hr hne hpr
      · exact hNoAdj p hp r hr hpr
      · exact hNoAdj r hr p hp hpr.symm
      · exact hC hp hr hne hpr
    have h := hInd _ (union_subset (filter_subset _ _) (filter_subset _ _)) hDC
    rwa [card_union_of_disjoint hDis] at h
  have hAC : A.card + C.card + P.card ≤ 5 := hSide x (Or.inl rfl)
  have hExtra : A.card + B.card + C.card + 2 * P.card ≤ 9 := by omega
  have hW (J : Finset (Fin 67)) (hJW : J ⊆ W) (hJ : G.IsIndepSet J) : J.card + P.card ≤ 3 := by
    have hJT : J ⊆ T := hJW.trans sdiff_subset
    have hMiss (z : Fin 67) (hz : z ∈ J) : z ≠ x ∧ z ≠ y ∧
        ¬ Bare G x z ∧ ¬ Bare G y z ∧ ¬ (G.Adj x z ∧ G.Adj y z) := by
      have hh := (mem_sdiff.mp (hJW hz)).2
      simp only [mem_union, mem_insert, mem_singleton, not_or] at hh
      exact ⟨hh.1.1, hh.1.2,
        fun h => hh.2.1.1 (mem_filter.mpr ⟨hJT hz, h⟩),
        fun h => hh.2.1.2 (mem_filter.mpr ⟨hJT hz, h⟩),
        fun h => hh.2.2 (mem_filter.mpr ⟨hJT hz, h⟩)⟩
    have hSafeY : Safe G (insert y J) :=
      safe_insert (safe_of_independent hJ) (fun z hz => (hMiss z hz).2.2.2.1)
        (fun u hu v hv h => hJ hu hv h.2.2.ne h.2.2)
    have hSafe : Safe G (insert x (insert y J)) := by
      apply safe_insert hSafeY
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hNonbare
        · exact (hMiss z hz).2.2.1
      · rintro u hu v hv ⟨hxu, hxv, huv⟩
        rcases mem_insert.mp hu with huEq | huJ
        · subst u
          rcases mem_insert.mp hv with hvEq | hvJ
          · subst v
            exact G.irrefl huv
          · exact (hMiss v hvJ).2.2.2.2 ⟨hxv, huv⟩
        · rcases mem_insert.mp hv with hvEq | hvJ
          · subst v
            exact (hMiss u huJ).2.2.2.2 ⟨hxu, huv.symm⟩
          · exact hJ huJ hvJ huv.ne huv
    have h := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl
      (insert_subset hxT (insert_subset hyT hJT)) hSafe (by
        rintro u hu v hv b hb ⟨huv, hub, hvb⟩
        simp only [mem_insert] at hu hv
        rcases hu with rfl | rfl | hu
        · exact ordinary_unique_misses_retained hx b hb hub
        · exact ordinary_unique_misses_retained hy b hb hub
        rcases hv with rfl | rfl | hv
        · exact ordinary_unique_misses_retained hx b hb hvb
        · exact ordinary_unique_misses_retained hy b hb hvb
        · exact hJ hu hv huv.ne huv)
    have hxJ : x ∉ J := fun hh => (hMiss x hh).1 rfl
    have hyJ : y ∉ J := fun hh => (hMiss y hh).2.1 rfl
    rw [card_insert_of_notMem (show x ∉ insert y J by simp [hne, hxJ]),
      card_insert_of_notMem hyJ] at h
    change P.card + (J.card + 1 + 1) + I.card ≤ 14 at h
    omega
  have hWC : W.card ≤ if P.card = 1 then 8 else 3 := by
    by_cases hp : P.card = 1
    · rw [if_pos hp]
      exact card_le_eight_of_independent_two hG (fun J hj hJI => by have h := hW J hj hJI; omega)
    · rw [if_neg hp]
      exact card_le_three_of_independent_one hG (fun J hj hJI => by have h := hW J hj hJI; omega)
  have hT : T.card ≤ if P.card = 1 then 17 else 10 := by
    have hCover : T ⊆ W ∪ (({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C)) := by
      intro z hz
      by_cases hm : z ∈ ({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C)
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hm⟩)
    have ht := (card_le_card hCover).trans (card_union_le _ _)
    have hh := card_union_le ({x, y} : Finset (Fin 67)) (A ∪ B ∪ C)
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at hh
    by_cases hp : P.card = 1 <;> simp [hp] at hWC ⊢ <;> omega
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hSpend
  omega

theorem nine_anchor_size_one_two_uniques_cross {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (ha : a ∈ I) (hP : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    (residue (G := G) I).card - 17 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  simpa [hP] using nine_anchor_two_uniques_cross_of_small_size hG hNo14 hI hLocal hSize ha (Or.inl hP) hx hy hne

theorem nine_anchor_size_two_two_uniques_cross {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (ha : a ∈ I) (hP : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    (residue (G := G) I).card - 10 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  simpa [hP] using nine_anchor_two_uniques_cross_of_small_size hG hNo14 hI hLocal hSize ha (Or.inr hP) hx hy hne

end Erdos151.Order67
