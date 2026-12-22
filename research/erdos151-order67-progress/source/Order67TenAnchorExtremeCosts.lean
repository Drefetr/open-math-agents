import Order67TenAnchorSizeTwoCost

/-! The cross costs of size-one and saturated private groups at ten anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem ten_anchor_size_one_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    R.card - 12 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 4 at hB
  have hPC : P.card = 1 := hOne
  have hWC : W.card ≤ 8 := card_le_eight_of_independent_two hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 12 ≤ crossContacts (G := G) I R a
  omega

open Classical in
/-- The sole-contact fibers of a saturated group are disjoint cliques of
size at most two. Every other residue vertex needs at least two contacts. -/
theorem local_anchor_saturated_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (ha : a ∈ I) (hSaturated : (privateGroup (G := G) I a).card + I.card = 14) :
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
  have hP : P.card + I.card = 14 := hSaturated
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
    have h := local_anchor_untouched_independent_budget hNo14 hI ha (P := P) Subset.rfl
      (singleton_subset_iff.mpr hxT) hInd
    rw [card_singleton] at h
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
      have h := local_anchor_untouched_independent_budget hNo14 hI ha (erase_subset _ _)
        (insert_subset (hT x hx) (singleton_subset_iff.mpr (hT y hy))) hInd
      have hPositive : 0 < P.card := card_pos.mpr ⟨p, hp⟩
      rw [card_erase_of_mem hp, show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at h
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
theorem ten_anchor_size_four_cross_ledger {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hFour : (privateGroup (G := G) I a).card = 4) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    (∀ p ∈ P, G.IsClique (fiber p : Set (Fin 67)) ∧ (fiber p).card ≤ 2) ∧
      R.card ≤ crossContacts (G := G) I R a ∧
      2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card :=
  local_anchor_saturated_cross_ledger hG hNo14 hI ha (by omega)

theorem ten_anchor_size_four_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hFour : (privateGroup (G := G) I a).card = 4) :
    let R := residue (G := G) I
    max R.card (2 * R.card - 8) ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
  obtain ⟨hFiber, hSum₁, hSum₂⟩ := ten_anchor_size_four_cross_ledger hG hNo14 hI hSize ha hFour
  change R.card ≤ crossContacts (G := G) I R a at hSum₁
  change 2 * R.card ≤ crossContacts (G := G) I R a + ∑ p ∈ P, (fiber p).card at hSum₂
  have h := sum_le_sum (s := P) (fun p hp => (hFiber p hp).2)
  have hBound : (∑ p ∈ P, (fiber p).card) ≤ 8 := by simpa [P, hFour] using h
  change max R.card (2 * R.card - 8) ≤ crossContacts (G := G) I R a
  exact max_le hSum₁ (by omega)

end Erdos151.Order67
