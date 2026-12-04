import Order67TenAnchorExtremeCosts
import Order67ElevenAnchorLinkBudget

/-! Bare-private cross costs for an independent eleven-set. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}

set_option maxHeartbeats 0

theorem eleven_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card ≤ 3 := by
  classical
  let A := I.erase a
  have hA : G.IsIndepSet A := hI.mono (Finset.coe_subset.mpr (erase_subset _ _))
  have hBase : Safe G (A ∪ P) := safe_union_of_independent hA
    ((privateGroup_independent I a).mono (Finset.coe_subset.mpr hP))
    (fun j hj p hp => privateGroup_pair_compatible j hj p (hP hp))
  have hAnchor (j x : Fin 67) (hj : j ∈ A ∪ P) (hx : x ∈ S) (h : G.Adj j x) : j ∈ A :=
    (mem_union.mp hj).resolve_right (fun hp => (mem_tenAnchorUntouched.mp (hS hx)).2 j hp h.symm)
  have hCombined : Safe G ((A ∪ P) ∪ S) := by
    refine safe_union_of_no_cross_triangle hBase hSafe ?_ ?_ ?_
    · intro j hj x hx hb
      exact residue_misses_anchors (mem_tenAnchorUntouched.mp (hS hx)).1 j
        (mem_of_mem_erase (hAnchor j x hj hx hb.1)) ⟨hb.1.symm, fun ⟨v, hvx, hvj⟩ => hb.2 ⟨v, hvj, hvx⟩⟩
    · rintro i hi j hj x hx ⟨hij, hix, hjx⟩
      exact hA (hAnchor i x hi hx hix) (hAnchor j x hj hx hjx) hij.ne hij
    · rintro x hx y hy j hj ⟨hxy, hxj, hyj⟩
      exact hPair x hx y hy j (hAnchor j x hj hx hxj.symm) ⟨hxy, hxj, hyj⟩
  have hAP : Disjoint A P := (privateGroup_disjoint_anchors I a).mono (erase_subset _ _) hP
  have hDisjoint : Disjoint (A ∪ P) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    have hxR := (mem_tenAnchorUntouched.mp (hS hxS)).1
    rcases mem_union.mp hx with hxA | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxA)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR (hP hxP)
  have hCap := hNo14 _ hCombined
  rw [card_union_of_disjoint hDisjoint, card_union_of_disjoint hAP, show A.card = 10 by
    simp [A, card_erase_of_mem ha, hSize]] at hCap
  omega

theorem eleven_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card ≤ 3 :=
  eleven_anchor_untouched_safe_budget hNo14 hI hSize ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

open Classical in
theorem eleven_anchor_size_three_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) ∧
      R.card ≤ crossContacts (G := G) I R a ∧
      2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let neighbors := fun x => P.filter (G.Adj x)
  let fiber := fun p : Fin 67 => R.filter (fun x => neighbors x = {p})
  have hP : P.card = 3 := hThree
  have hPos (x : Fin 67) (hx : x ∈ R) : 1 ≤ (neighbors x).card := by
    by_contra! hNone
    have hEmpty : neighbors x = ∅ := card_eq_zero.mp (by omega)
    have hxT : x ∈ tenAnchorUntouched G I P := mem_tenAnchorUntouched.mpr ⟨hx, fun p hp hxp => by
      have h := mem_filter.mpr ⟨hp, hxp⟩
      change p ∈ neighbors x at h
      simp [hEmpty] at h⟩
    have hInd : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha (P := P) Subset.rfl
      (singleton_subset_iff.mpr hxT) hInd
    rw [hP, card_singleton] at h
    omega
  have hFiber (p : Fin 67) (hp : p ∈ P) : G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2 := by
    have hCl : G.IsClique (fiber p : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMissing
      have hT (u : Fin 67) (hu : u ∈ fiber p) : u ∈ tenAnchorUntouched G I (P.erase p) := by
        obtain ⟨huR, huEq⟩ := mem_filter.mp hu
        refine mem_tenAnchorUntouched.mpr ⟨huR, fun v hv huv => ?_⟩
        have hmem : v ∈ neighbors u := mem_filter.mpr ⟨mem_of_mem_erase hv, huv⟩
        exact (mem_erase.mp hv).1 (by simpa only [huEq, mem_singleton] using hmem)
      have hInd : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro u hu v hv hNe huv
        simp only [mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hNe rfl
        · exact hMissing huv
        · exact hMissing huv.symm
        · exact hNe rfl
      have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha (erase_subset _ _)
        (insert_subset (hT x hx) (singleton_subset_iff.mpr (hT y hy))) hInd
      rw [card_erase_of_mem hp, hP, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at h
      omega
    refine ⟨hCl, ?_⟩
    by_contra! hBig
    obtain ⟨K, hK, hc⟩ := exists_subset_card_eq (show 3 ≤ (fiber p).card by omega)
    have hTri : G.IsNClique 3 K := ⟨hCl.subset hK, hc⟩
    apply hG _ (hTri.insert (a := p) ?_)
    intro x hx
    have hm : p ∈ neighbors x := by rw [(mem_filter.mp (hK hx)).2]; simp
    exact (mem_filter.mp hm).2.symm
  let S := R.filter fun x => (neighbors x).card = 1
  have hCover : P.biUnion fiber = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hxp⟩ := mem_biUnion.mp hx
      obtain ⟨hxR, hxEq⟩ := mem_filter.mp hxp
      exact mem_filter.mpr ⟨hxR, by simp [hxEq]⟩
    · intro hx
      obtain ⟨hxR, hxOne⟩ := mem_filter.mp hx
      obtain ⟨p, hEq⟩ := card_eq_one.mp hxOne
      have hp : p ∈ neighbors x := by rw [hEq]; simp
      exact mem_biUnion.mpr ⟨p, (mem_filter.mp hp).1, mem_filter.mpr ⟨hxR, hEq⟩⟩
  have hDis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (fiber p) (fiber q) := by
    intro p _ q _ hn
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact hn (singleton_inj.mp ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2))
  have hScard : S.card = ∑ p ∈ P, (fiber p).card :=
    (congrArg card hCover).symm.trans (card_biUnion hDis)
  have hSum₁ : R.card ≤ crossContacts (G := G) I R a := by simpa [crossContacts, R, neighbors, P] using sum_le_sum hPos
  have hSum₂ : 2 * R.card ≤ crossContacts (G := G) I R a + S.card := by
    have hSsum : S.card = ∑ x ∈ R, if (neighbors x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp [S]
    rw [hSsum]
    change 2 * R.card ≤ (∑ x ∈ R, (neighbors x).card) + _
    rw [← sum_add_distrib]
    have h2 : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← h2]
    exact sum_le_sum fun x hx => by have := hPos x hx; split <;> omega
  exact ⟨hFiber, hSum₁, hScard ▸ hSum₂⟩

open Classical in
/-- Every residual vertex meets a saturated three-vertex private group. -/
theorem eleven_anchor_saturated_meets_residue {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3)
    (hx : x ∈ residue (G := G) I) :
    1 ≤ ((privateGroup (G := G) I a).filter (G.Adj x)).card := by
  classical
  by_contra! hNone
  have hEmpty : ((privateGroup (G := G) I a).filter (G.Adj x)).card = 0 := by omega
  have hxT : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
    apply mem_tenAnchorUntouched.mpr
    refine ⟨hx, ?_⟩
    intro p hp hxp
    have hp' : p ∈ (privateGroup (G := G) I a).filter (G.Adj x) := mem_filter.mpr ⟨hp, hxp⟩
    have := card_pos.mpr ⟨p,hp'⟩
    omega
  have hInd : G.IsIndepSet ({x} : Finset (Fin 67)) := by
    intro u hu v hv hne
    simp only [mem_coe, mem_singleton] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  have h := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl
    (singleton_subset_iff.mpr hxT) hInd
  rw [hThree, card_singleton] at h
  omega

theorem eleven_anchor_size_three_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    max R.card (2 * R.card - 6) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  obtain ⟨hFiber, hSum₁, hSum₂⟩ := eleven_anchor_size_three_cross_ledger hG hNo14 hI hSize ha hThree
  change R.card ≤ crossContacts (G := G) I R a at hSum₁
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSum₂
  have h := sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hBound : (∑ p ∈ P, (fiber p).card) ≤ 6 := by simpa [P, hThree] using h
  change max R.card (2 * R.card - 6) ≤ crossContacts (G := G) I R a
  exact max_le hSum₁ (by omega)


/-- A size-two private group leaves at most three residual vertices untouched. -/
theorem eleven_anchor_size_two_untouched_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    G.IsClique (tenAnchorUntouched G I (privateGroup (G := G) I a) : Set (Fin 67)) := by
  classical
  intro x hx y hy hne
  by_contra hMissing
  let S : Finset (Fin 67) := {x, y}
  have hS : S ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
    intro z hz
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hInd : G.IsIndepSet S := by
    intro v hv w hw hn hwv
    simp only [mem_coe, S, mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hn rfl
    · exact hMissing hwv
    · exact hMissing hwv.symm
    · exact hn rfl
  have hc := eleven_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  have hCard : S.card = 2 := by simp [S, hne]
  rw [hTwo, hCard] at hc
  omega

/-- A size-two private group has the scanner's baseline cross cost. -/
theorem eleven_anchor_size_two_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    (residue (G := G) I).card - 3 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨J, hJ, hCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    exact hG J ⟨(eleven_anchor_size_two_untouched_clique hNo14 hI hSize ha hTwo).subset hJ, hCard⟩
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

open Classical in
theorem eleven_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card ≤ 3 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card ≤ 2 := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hxB : x ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCards := card_sdiff_add_card_eq_card (insert_subset hxT (filter_subset (Bare G x) T))
  rw [card_insert_of_notMem hxB] at hCards
  refine ⟨by simpa [W, Nat.add_assoc] using hCards.symm, eleven_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl
    (filter_subset _ _) (bareNeighbors_independent G T x), ?_⟩
  intro J hJ hIndep
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 (mem_insert_self _ _)
  have hJT : J ⊆ T := hJ.trans sdiff_subset
  have hSafe : Safe G (insert x J) := safe_insert (safe_of_independent hIndep)
    (fun y hy h => (mem_sdiff.mp (hJ hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hJT hy, h⟩)))
    (fun y hy z hz h => hIndep hy hz h.2.2.ne h.2.2)
  have hCap := eleven_anchor_untouched_safe_budget hNo14 hI hSize ha (P := P) Subset.rfl
    (insert_subset hxT hJT) hSafe (by
      intro y hy z hz i hi
      rintro ⟨hyz, hyi, hzi⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact ordinary_unique_misses_retained hx i hi hyi
      rcases mem_insert.mp hz with rfl | hz
      · exact ordinary_unique_misses_retained hx i hi hzi
      exact hIndep hy hz hyz.ne hyz)
  rw [card_insert_of_notMem hxJ] at hCap
  change P.card + (J.card + 1) ≤ 3 at hCap
  change P.card + J.card ≤ 2
  omega


/-- A size-two group with an ordinary-unique residual contact pays one more
cross edge than its baseline. -/
theorem eleven_anchor_size_two_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (residue (G := G) I).card - 2 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 3 at hB
  have hPC : P.card = 2 := hTwo
  have hEmpty : W.card = 0 := by
    by_contra! hPos
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
      intro u hu v hv hne
      simp only [mem_coe, mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    have hc := hW {y} (singleton_subset_iff.mpr hy) hInd
    rw [card_singleton] at hc
    change P.card + 1 ≤ 2 at hc
    omega
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

/-- A size-one group with an ordinary-unique residual vertex has at most six
untouched residual vertices. -/
theorem eleven_anchor_size_one_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 11) (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (residue (G := G) I).card - 6 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 3 at hB
  have hPC : P.card = 1 := hOne
  have hClique : G.IsClique (W : Set (Fin 67)) := by
    intro u hu v hv hne
    by_contra hmissing
    have hInd : G.IsIndepSet ({u,v} : Finset (Fin 67)) := by
      intro a ha b hb hne' hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hne' rfl
      · exact hmissing hab
      · exact hmissing hab.symm
      · exact hne' rfl
    have hSub : ({u,v} : Finset (Fin 67)) ⊆ W := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have h := hW {u,v} hSub hInd
    have hCard : ({u,v} : Finset (Fin 67)).card = 2 := by simp [hne]
    rw [hCard] at h
    change P.card + 2 ≤ 2 at h
    omega
  have hWCard : W.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨J,hJ,hCard⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact hG J ⟨hClique.subset hJ,hCard⟩
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + crossContacts (G := G) I (residue (G := G) I) a at hSpend
  omega

end Erdos151.Order67
