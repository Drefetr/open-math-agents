import Order67TenAnchorCross

/-! Size-three links at equality in the twelve-vertex ten-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

theorem local_anchor_near_saturated_untouched_pair {I : Finset (Fin 67)} {a x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hSize : (privateGroup (G := G) I a).card + I.card = 13)
    (hx : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hy : y ∈ tenAnchorUntouched G I (privateGroup (G := G) I a)) (hne : x ≠ y) :
    Bare G x y ∨ ∃ i ∈ I.erase a, G.Adj x i ∧ G.Adj y i := by
  classical
  by_cases hBare : Bare G x y
  · exact Or.inl hBare
  right
  by_contra hCommon
  obtain ⟨hxR, hxP⟩ := mem_tenAnchorUntouched.mp hx
  obtain ⟨hyR, hyP⟩ := mem_tenAnchorUntouched.mp hy
  have hOut (v : Fin 67) (hv : v ∈ residue (G := G) I) :
      v ∉ I ∪ privateGroup (G := G) I a := by
    intro h
    exact (mem_union.mp h).elim (mem_residue.mp hv).1
      (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hv)
  exact near_saturated_pair_absurd hNo14 ha (by omega : (privateGroup (G := G) I a).card = 13 - I.card)
    (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a) privateGroup_pair_compatible
    (hOut x hxR) (hOut y hyR) hne hxP hyP
    (fun j hj => residue_misses_anchors hxR j (mem_of_mem_erase hj))
    (fun j hj => residue_misses_anchors hyR j (mem_of_mem_erase hj)) hBare
    (fun _ j hj h => hCommon ⟨j, hj, h⟩)

theorem ten_anchor_size_three_untouched_pair {I : Finset (Fin 67)} {a x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3)
    (hx : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a))
    (hy : y ∈ tenAnchorUntouched G I (privateGroup (G := G) I a)) (hne : x ≠ y) :
    Bare G x y ∨ ∃ i ∈ I.erase a, G.Adj x i ∧ G.Adj y i :=
  local_anchor_near_saturated_untouched_pair hNo14 hI ha (by omega) hx hy hne

open Classical in
theorem ten_anchor_size_three_link_subset_untouched {I : Finset (Fin 67)} (a : Fin 67) :
    let R := residue (G := G) I
    R.filter (G.Adj a) ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a) := by
  classical
  dsimp only
  intro x hx
  obtain ⟨hxR, hax⟩ := mem_filter.mp hx
  refine mem_tenAnchorUntouched.mpr ⟨hxR, fun p hp hxp => ?_⟩
  exact (privateGroup_bare hp).2 ⟨x, hax.symm, hxp⟩

open Classical in
/-- With cross cost nine, the untouched triangle contributes at most one
link vertex when every residue vertex has at most two ordinary anchors. -/
theorem ten_anchor_size_three_tight_link_le_one {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hThree : (privateGroup (G := G) I a).card = 3)
    (hR : (residue (G := G) I).card = 12)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 9)
    (hOrdinary : ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2) :
    ((residue (G := G) I).filter (G.Adj a)).card ≤ 1 := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let L := R.filter (G.Adj a)
  have hTCl : G.IsClique (T : Set (Fin 67)) := ten_anchor_size_three_untouched_clique hNo14 hI hSize ha hThree
  have hTge := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hTge
  have hCR : crossContacts (G := G) I R a = 9 := hCross
  have hRR : R.card = 12 := hR
  have hTL : 3 ≤ T.card := by omega
  change L.card ≤ 1
  by_contra! hBig
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hBig
  have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hx
  have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a hy
  have hOutside : ¬ T ⊆ ({x, y} : Finset (Fin 67)) := by
    intro h
    have hc := card_le_card h
    rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hxy]] at hc
    omega
  obtain ⟨z, hzT, hzNot⟩ := not_subset.mp hOutside
  have hzx : z ≠ x := fun h => hzNot (by simp [h])
  have hzy : z ≠ y := fun h => hzNot (by simp [h])
  have hxy' := hTCl hxT hyT hxy
  have hxz' := hTCl hxT hzT hzx.symm
  have hyz' := hTCl hyT hzT hzy.symm
  obtain ⟨j, hj, hxj, hyj⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hyT hxy).resolve_left
    (fun h => h.2 ⟨z, hxz'.symm, hyz'.symm⟩)
  obtain ⟨k, hk, hxk, hzk⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hzT hzx.symm).resolve_left
    (fun h => h.2 ⟨y, hxy'.symm, hyz'⟩)
  have hPair : ({a, j} : Finset (Fin 67)) ⊆ ordinaryNeighbors (G := G) I x := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_ordinaryNeighbors.mpr ⟨ha, (mem_filter.mp hx).2.symm⟩
    · exact mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hj, hxj⟩
  have hxN := eq_of_subset_of_card_le hPair (by
    rw [show ({a, j} : Finset (Fin 67)).card = 2 by simp [(mem_erase.mp hj).1.symm]]
    exact hOrdinary x (mem_filter.mp hx).1)
  have hkN := mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hk, hxk⟩
  rw [← hxN, mem_insert, mem_singleton] at hkN
  have hkj : k = j := hkN.resolve_left (mem_erase.mp hk).1
  have hTriangle : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy', hxz', hyz', rfl⟩
  apply hG _ (hTriangle.insert (a := j) ?_)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hxj.symm
  · exact hyj.symm
  · exact hkj ▸ hzk.symm

/-- At cross cost ten, the untouched part still has a second vertex, which
must be joined to the ordinary unique by an ambient bare edge. -/
theorem ten_anchor_size_three_tight_unique_has_bare_partner {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hThree : (privateGroup (G := G) I a).card = 3)
    (hR : (residue (G := G) I).card = 12)
    (hCross : crossContacts (G := G) I (residue (G := G) I) a = 10)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    ∃ y ∈ residue (G := G) I, Bare G x y := by
  classical
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  have hT := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hT
  change R.card = 12 at hR
  change crossContacts (G := G) I R a = 10 at hCross
  have hOutside : ¬ T ⊆ {x} := by
    intro h
    have hc := card_le_card h
    rw [card_singleton] at hc
    omega
  obtain ⟨y, hy, hNot⟩ := not_subset.mp hOutside
  have hxy : x ≠ y := fun h => hNot (by simp [h])
  refine ⟨y, (mem_tenAnchorUntouched.mp hy).1, ?_⟩
  exact (ten_anchor_size_three_untouched_pair hNo14 hI hSize ha hThree hxT hy hxy).resolve_right
    (fun ⟨i, hi, hxi, _⟩ => ordinary_unique_misses_retained hx i hi hxi)

/-- Exact ordinary incidence at the lower bound excludes every vertex with
three or more ordinary anchor neighbors. -/
theorem ten_anchor_exact_ordinary_contacts_le_two {I : Finset (Fin 67)}
    (hLocal : OrdinaryLocal G I)
    (hExact : let R := residue (G := G) I
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card) :
    ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2 := by
  classical
  let R := residue (G := G) I
  let degree := fun x => (ordinaryNeighbors (G := G) I x).card
  let count := fun x => degree x + if degree x = 1 then 1 else 0
  have hUnique : (R.filter fun x => degree x = 1).card = ∑ x ∈ R, if degree x = 1 then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  have hSum : (∑ x ∈ R, count x) = ∑ _x ∈ R, (2 : Nat) := by
    change (∑ x ∈ R, degree x) + (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card at hExact
    rw [ordinaryUnique_card_sum] at hExact
    change (∑ x ∈ R, degree x) + (R.filter fun x => degree x = 1).card = 2 * R.card at hExact
    rw [hUnique] at hExact
    simpa [count, sum_add_distrib, Nat.mul_comm] using hExact
  have hLow (x : Fin 67) (hx : x ∈ R) : 2 ≤ count x := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hPos : 0 < degree x := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    dsimp [count]
    split <;> omega
  intro x hx
  have hc := (sum_eq_sum_iff_of_le hLow).mp hSum.symm x hx
  change degree x ≤ 2
  exact (Nat.le_add_right _ _).trans_eq hc.symm

end Erdos151.Order67
