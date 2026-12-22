import Order67TenAnchorSizeTwoCost

/-! The additional cross-edge unit for a size-two group hosting two uniques. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

/-- An ordinary unique vertex sees its anchor. -/
theorem unique_anchor_contact {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) : G.Adj x a := by
  have h : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  exact (mem_ordinaryNeighbors.mp h).2

/-- The local clique-fiber property makes two uniques at one anchor adjacent. -/
theorem two_uniques_adjacent {I : Finset (Fin 67)} {a x y : Fin 67}
    (hLocal : OrdinaryLocal G I) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) : G.Adj x y := by
  have hPrivate (z : Fin 67) (hz : z ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
      OrdinaryPrivateAt G I a z :=
    ⟨(mem_residue.mp (mem_filter.mp hz).1).1, unique_anchor_contact hz,
      fun j hj hn => ordinary_unique_misses_retained hz j (mem_erase.mpr ⟨hn, hj⟩)⟩
  exact hLocal.2 a ha x y (hPrivate x hx) (hPrivate y hy) hne

open Classical in
private theorem bare_class_le_one {T : Finset (Fin 67)} {u v : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hvT : v ∈ T) (huv : G.Adj u v)
    (hNonbare : ¬ Bare G u v) :
    let A := T.filter (Bare G u)
    A.card ≤ 1 := by
  classical
  let A := T.filter (Bare G u)
  have hvA : v ∉ A := fun hv => hNonbare (mem_filter.mp hv).2
  have hMiss (w : Fin 67) (hw : w ∈ A) : ¬ G.Adj v w := fun h =>
    (mem_filter.mp hw).2.2 ⟨v, huv.symm, h⟩
  have hA : G.IsIndepSet A := by
    intro y hy z hz _ hyz
    exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩
  have hSafe := indep_insert_of_misses hA hMiss
  have hCap := hInd (insert v A) (insert_subset hvT (filter_subset _ _)) hSafe
  rw [card_insert_of_notMem hvA] at hCap
  change A.card ≤ 1
  omega

open Classical in
/-- Common neighbors of an edge form an independent set in a four-clique-free graph. -/
theorem common_set_independent {T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hxy : G.Adj x y) :
    G.IsIndepSet (T.filter (fun z => G.Adj x z ∧ G.Adj y z) : Finset (Fin 67)) := by
  classical
  intro u hu v hv _ huv
  obtain ⟨hxu, hyu⟩ := (mem_filter.mp hu).2
  obtain ⟨hxv, hyv⟩ := (mem_filter.mp hv).2
  have hTri : G.IsNClique 3 ({x, y, u} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, u, hxy, hxu, hyu, rfl⟩
  apply hG _ (hTri.insert (a := v) ?_)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxv.symm
  · exact hyv.symm
  · exact huv.symm

open Classical in
private theorem no_bare_class_when_two_common {T : Finset (Fin 67)} {x y : Fin 67}
    (hInd : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) (hxy : G.Adj x y)
    (hC : let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
      C.card = 2 ∧ G.IsIndepSet C) :
    let A := T.filter (Bare G x)
    A.card = 0 := by
  classical
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  let A := T.filter (Bare G x)
  obtain ⟨hc, hIndependent⟩ := hC
  by_contra! hNonempty
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
  have hvC : v ∉ C := fun h => (mem_filter.mp hv).2.2 ⟨y, hxy.symm, (mem_filter.mp h).2.2⟩
  have hMiss (z : Fin 67) (hz : z ∈ C) : ¬ G.Adj v z := fun hvz =>
    (mem_filter.mp hv).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hvz.symm⟩
  have hBound := hInd (insert v C) (insert_subset (mem_filter.mp hv).1 (filter_subset _ _))
    (indep_insert_of_misses hIndependent hMiss)
  rw [card_insert_of_notMem hvC, hc] at hBound
  omega

private theorem safe_three_of_unique_pair {x y z : Fin 67}
    (hxy : ¬ Bare G x y) (hxz : ¬ Bare G x z) (hyz : ¬ Bare G y z)
    (hCommon : ¬ (G.Adj x z ∧ G.Adj y z)) : Safe G {x, y, z} := by
  classical
  have hOne : G.IsIndepSet ({z} : Finset (Fin 67)) := by
    intro u hu v hv hne
    simp only [mem_coe, mem_singleton] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  have hPair : Safe G ({y, z} : Finset (Fin 67)) := safe_insert (safe_of_independent hOne)
    (by intro w hw; simp only [mem_singleton] at hw; exact hw.symm ▸ hyz)
    (by rintro u hu v hv ⟨_, _, huv⟩; simp only [mem_singleton] at hu hv; exact huv.ne (hu.trans hv.symm))
  apply safe_insert hPair
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · rintro u hu v hv ⟨hxu, hxv, huv⟩
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.irrefl huv
    · exact hCommon ⟨hxv, huv⟩
    · exact hCommon ⟨hxu, huv.symm⟩
    · exact G.irrefl huv

/-- The two bare-neighbor classes and the ordinary common-neighbor class
account for at most three vertices other than the two uniques. -/
theorem local_anchor_two_uniques_cross_cost_of_near_saturation {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (ha : a ∈ I)
    (hSize : (privateGroup (G := G) I a).card + I.card = 12)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let R := residue (G := G) I
    R.card - 5 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hyT : y ∈ T := ten_anchor_unique_is_untouched hy
  have hxy := two_uniques_adjacent hLocal ha hx hy hne
  have hNonbare : ¬ Bare G x y := fun h => h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hReverse : ¬ Bare G y x := fun h => h.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩
  have hInd (S : Finset (Fin 67)) (hS : S ⊆ T) (hIndep : G.IsIndepSet S) : S.card ≤ 2 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hS hIndep
    change P.card + S.card + I.card ≤ 14 at h
    change P.card + I.card = 12 at hSize
    omega
  have hA : A.card ≤ 1 := bare_class_le_one hInd hyT hxy hNonbare
  have hB : B.card ≤ 1 := bare_class_le_one hInd hxT hxy.symm hReverse
  have hCInd : G.IsIndepSet C := common_set_independent hG hxy
  have hC : C.card ≤ 2 := hInd C (filter_subset _ _) hCInd
  have hExtra : (A ∪ B ∪ C).card ≤ 3 := by
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    by_cases hFull : C.card = 2
    · have hAZ : A.card = 0 := no_bare_class_when_two_common hInd hxy ⟨hFull, hCInd⟩
      have hBZ : B.card = 0 := no_bare_class_when_two_common hInd hxy.symm (by
        have hSwap : T.filter (fun z => G.Adj y z ∧ G.Adj x z) = C := by ext z; simp [C, and_comm]
        rw [hSwap]
        exact ⟨hFull, hCInd⟩)
      omega
    · omega
  have hCover : T ⊆ ({x, y} : Finset (Fin 67)) ∪ (A ∪ B ∪ C) := by
    intro z hz
    by_contra hMiss
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hMiss
    obtain ⟨⟨hzx, hzy⟩, ⟨hNA, hNB⟩, hNC⟩ := hMiss
    have hxz : ¬ Bare G x z := fun h => hNA (mem_filter.mpr ⟨hz, h⟩)
    have hyz : ¬ Bare G y z := fun h => hNB (mem_filter.mpr ⟨hz, h⟩)
    have hCommon : ¬ (G.Adj x z ∧ G.Adj y z) := fun h => hNC (mem_filter.mpr ⟨hz, h⟩)
    let W : Finset (Fin 67) := {x, y, z}
    have hWT : W ⊆ T := insert_subset hxT (insert_subset hyT (singleton_subset_iff.mpr hz))
    have hW := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl hWT
      (safe_three_of_unique_pair hNonbare hxz hyz hCommon) (by
        intro u hu v hv i hi
        rintro ⟨huv, hui, hvi⟩
        simp only [W, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hui
        · exact ordinary_unique_misses_retained hy i hi hui
        rcases hv with rfl | rfl | rfl
        · exact ordinary_unique_misses_retained hx i hi hvi
        · exact ordinary_unique_misses_retained hy i hi hvi
        · exact G.irrefl huv)
    have hCard : W.card = 3 := by simp [W, hne, Ne.symm hzx, Ne.symm hzy]
    rw [hCard] at hW
    change P.card + I.card = 12 at hSize
    omega
  have hUpper := (card_le_card hCover).trans (card_union_le _ _)
  have hPair : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
  rw [hPair] at hUpper
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card - 5 ≤ crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_two_two_uniques_cross_cost {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I)
    (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) :
    let R := residue (G := G) I
    R.card - 5 ≤ crossContacts (G := G) I R a :=
  local_anchor_two_uniques_cross_cost_of_near_saturation hG hNo14 hI hLocal ha
    (by omega) hx hy hne

end Erdos151.Order67
