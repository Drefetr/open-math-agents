import Order67TenAnchorResidueBudget
import Order67ResidualDensity

/-! Untouched residues bound the edge cost of a ten-anchor private group. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

noncomputable def tenAnchorUntouched (G : SimpleGraph (Fin 67)) (I P : Finset (Fin 67)) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter fun x => ∀ p ∈ P, ¬ G.Adj x p

theorem mem_tenAnchorUntouched {I P : Finset (Fin 67)} {x : Fin 67} :
    x ∈ tenAnchorUntouched G I P ↔ x ∈ residue (G := G) I ∧ ∀ p ∈ P, ¬ G.Adj x p := by
  classical
  exact mem_filter

/-- A safe piece of the untouched residue can join any subfamily of the
private group if no retained anchor closes a triangle on that piece. -/
theorem local_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card + I.card ≤ 14 := by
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
  rw [card_union_of_disjoint hDisjoint, card_union_of_disjoint hAP, show A.card = I.card - 1 by
    simp [A, card_erase_of_mem ha]] at hCap
  have hPositive : 0 < I.card := card_pos.mpr ⟨a, ha⟩
  omega

theorem local_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card + I.card ≤ 14 :=
  local_anchor_untouched_safe_budget hNo14 hI ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

theorem ten_anchor_untouched_safe_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hSafe : Safe G S)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I.erase a, ¬ (G.Adj x y ∧ G.Adj x i ∧ G.Adj y i)) :
    P.card + S.card ≤ 4 := by
  have h := local_anchor_untouched_safe_budget hNo14 hI ha hP hS hSafe hPair
  omega

theorem ten_anchor_untouched_independent_budget {I P S : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hP : P ⊆ privateGroup (G := G) I a) (hS : S ⊆ tenAnchorUntouched G I P) (hInd : G.IsIndepSet S) :
    P.card + S.card ≤ 4 :=
  ten_anchor_untouched_safe_budget hNo14 hI hSize ha hP hS (safe_of_independent hInd)
    (fun _ hx _ hy _ _ h => hInd hx hy h.1.ne h.1)

open Classical in
/-- Bare neighbors of the same vertex are ordinary independent. -/
theorem bareNeighbors_independent (G : SimpleGraph (Fin 67)) (T : Finset (Fin 67)) (x : Fin 67) :
    G.IsIndepSet (T.filter (Bare G x) : Finset (Fin 67)) := by
  classical
  intro y hy z hz _ hyz
  exact (mem_filter.mp hy).2.2 ⟨z, (mem_filter.mp hz).2.1.symm, hyz.symm⟩

/-- An ordinary unique vertex misses every other anchor. -/
theorem ordinary_unique_misses_retained {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (i : Fin 67) (hi : i ∈ I.erase a) :
    ¬ G.Adj x i := by
  intro h
  have hiN := mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hi, h⟩
  have hiEq : i = a := by simpa only [(mem_filter.mp hx).2, mem_singleton] using hiN
  exact (mem_erase.mp hi).1 hiEq

theorem ten_anchor_unique_is_untouched {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  refine mem_tenAnchorUntouched.mpr ⟨(mem_filter.mp hx).1, ?_⟩
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [(mem_filter.mp hx).2]; simp
  intro p hp hxP
  exact (privateGroup_bare hp).2 ⟨x, (mem_ordinaryNeighbors.mp haN).2, hxP⟩

open Classical in
/-- A unique vertex and its bare neighbors account for a bounded part of
the untouched set. Every independent set in the remainder can join it. -/
theorem local_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card + I.card ≤ 14 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card + I.card ≤ 13 := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hxB : x ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCards := card_sdiff_add_card_eq_card (insert_subset hxT (filter_subset (Bare G x) T))
  rw [card_insert_of_notMem hxB] at hCards
  refine ⟨by simpa [W, Nat.add_assoc] using hCards.symm, local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl
    (filter_subset _ _) (bareNeighbors_independent G T x), ?_⟩
  intro J hJ hIndep
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 (mem_insert_self _ _)
  have hJT : J ⊆ T := hJ.trans sdiff_subset
  have hSafe : Safe G (insert x J) := safe_insert (safe_of_independent hIndep)
    (fun y hy h => (mem_sdiff.mp (hJ hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hJT hy, h⟩)))
    (fun y hy z hz h => hIndep hy hz h.2.2.ne h.2.2)
  have hCap := local_anchor_untouched_safe_budget hNo14 hI ha (P := P) Subset.rfl
    (insert_subset hxT hJT) hSafe (by
      intro y hy z hz i hi
      rintro ⟨hyz, hyi, hzi⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact ordinary_unique_misses_retained hx i hi hyi
      rcases mem_insert.mp hz with rfl | hz
      · exact ordinary_unique_misses_retained hx i hi hzi
      exact hIndep hy hz hyz.ne hyz)
  rw [card_insert_of_notMem hxJ] at hCap
  change P.card + (J.card + 1) + I.card ≤ 14 at hCap
  change P.card + J.card + I.card ≤ 13
  omega

open Classical in
theorem ten_anchor_untouched_unique_split {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let P := privateGroup (G := G) I a
    let T := tenAnchorUntouched G I P
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    T.card = W.card + B.card + 1 ∧ P.card + B.card ≤ 4 ∧
      ∀ J ⊆ W, G.IsIndepSet J → P.card + J.card ≤ 3 := by
  obtain ⟨hCard, hBare, hRemain⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  exact ⟨hCard, by omega, fun J hJ hInd => by have h := hRemain J hJ hInd; omega⟩

/-- Each touched residue vertex accounts for at least one cross edge. -/
theorem ten_anchor_untouched_add_cross {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    R.card ≤ T.card + crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  have hSub : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hCard := card_sdiff_add_card_eq_card hSub
  have hCount : (R \ T).card ≤ ∑ x ∈ R \ T, (P.filter (G.Adj x)).card := by
    have hPoint (x : Fin 67) (hx : x ∈ R \ T) : 1 ≤ (P.filter (G.Adj x)).card := by
      obtain ⟨hxR, hxT⟩ := mem_sdiff.mp hx
      have hTouch : ¬ ∀ p ∈ P, ¬ G.Adj x p := fun h => hxT (mem_tenAnchorUntouched.mpr ⟨hxR, h⟩)
      push Not at hTouch
      obtain ⟨p, hp, hxp⟩ := hTouch
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hxp⟩⟩
    simpa using sum_le_sum hPoint
  have hCross := hCount.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
  change (R \ T).card ≤ crossContacts (G := G) I R a at hCross
  change R.card ≤ T.card + crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_three_untouched_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3) :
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
  have hc := ten_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  have hCard : S.card = 2 := by simp [S, hne]
  rw [hThree, hCard] at hc
  omega

theorem ten_anchor_size_three_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3) :
    let R := residue (G := G) I
    let U := ordinaryUnique (G := G) I R a
    R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let U := ordinaryUnique (G := G) I R a
  have hSpend : R.card ≤ T.card + crossContacts (G := G) I R a := ten_anchor_untouched_add_cross a
  by_cases hNoUnique : U.card = 0
  · have hT : T.card ≤ 3 := by
      by_contra! hBig
      obtain ⟨J, hJ, hCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
      exact hG J ⟨(ten_anchor_size_three_untouched_clique hNo14 hI hSize ha hThree).subset hJ, hCard⟩
    change R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a
    rw [if_pos hNoUnique]
    omega
  · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hNoUnique)
    let B := T.filter (Bare G x)
    let W := T \ insert x B
    obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
    change T.card = W.card + B.card + 1 at hT
    change P.card + B.card ≤ 4 at hB
    have hPC : P.card = 3 := hThree
    have hEmpty : W.card = 0 := by
      by_contra! hPos
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
      have hInd : G.IsIndepSet ({y} : Finset (Fin 67)) := by
        intro u hu v hv hne
        simp only [mem_coe, mem_singleton] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have hc := hW {y} (singleton_subset_iff.mpr hy) hInd
      rw [card_singleton] at hc
      change P.card + 1 ≤ 3 at hc
      omega
    change R.card - (if U.card = 0 then 3 else 2) ≤ crossContacts (G := G) I R a
    rw [if_neg hNoUnique]
    omega

end Erdos151.Order67
