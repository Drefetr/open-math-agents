import Order67TenHighTenGeometryCycles

/-! Saturated private-low fibers at a six-spoke high. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ordinary_contacts_sum_comm (G : SimpleGraph (Fin 67))
    (S T : Finset (Fin 67)) :
    (∑ x ∈ S, ordinaryContacts G T x) = ∑ y ∈ T, ordinaryContacts G S y := by
  calc
    _ = ∑ x ∈ S, (T.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
    _ = ∑ y ∈ T, (S.bipartiteBelow G.Adj y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (S.bipartiteBelow G.Adj y).card = (S.filter (G.Adj y)).card
      congr 1
      ext x
      simp [G.adj_comm y x]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 12000 in
open Classical in
theorem Context.ten_six_spoke_fiber_structure (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) {C : Finset (Fin 67)} (hC : G.IsIndepSet C)
    (hC6 : C.card = 6) (hCL : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x) :
    (∀ a ∈ C, (fiber G C (lows H \ C) a).card = 5) ∧
      (∀ a ∈ C, ∀ v ∈ H.erase u, ¬ G.Adj a v) := by
  have hNo (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
      (hNew : J \ C ⊆ lows H) : 1 < (C \ J).card := by
    by_contra! hLost
    have hJL : J ⊆ lows H := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact hCL hxC
      · exact hNew (mem_sdiff.mpr ⟨hx, hxC⟩)
    have hPart := card_sdiff_add_card_inter C J
    exact c.ten_no_low_eight_retaining_five hAlpha hSpokes hu hCL hOld hJ hJL hJ8 (by omega)
  let O := lows H \ C
  let U := O.filter fun x => ordinaryContacts G C x = 0
  let P := oneContact G C O
  have hUL : U ⊆ lows H := (filter_subset _ _).trans sdiff_subset
  have hUC : Disjoint U C := disjoint_left.mpr fun x hx hxC =>
    (mem_sdiff.mp (mem_filter.mp hx).1).2 hxC
  have hMiss (x : Fin 67) (hx : x ∈ U) : ∀ y ∈ C, ¬ G.Adj x y := by
    intro y hy hxy
    have hZero := (mem_filter.mp hx).2
    have hPos : 0 < ordinaryContacts G C x :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
    omega
  have hUCl : G.IsClique (U : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    let J := insert x (insert y C)
    have hyC : y ∉ C := fun h => disjoint_left.mp hUC hy h
    have hxIns : x ∉ insert y C := fun h =>
      (mem_insert.mp h).elim hxy (fun hxC => disjoint_left.mp hUC hx hxC)
    have hyInd : G.IsIndepSet (insert y C : Finset (Fin 67)) :=
      indep_insert_of_misses hC (hMiss y hy)
    have hJ : G.IsIndepSet J := indep_insert_of_misses hyInd (fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact hNot
      · exact hMiss x hx z hz)
    have hJ8 : J.card = 8 := by rw [show J = insert x (insert y C) from rfl,
      card_insert_of_notMem hxIns, card_insert_of_notMem hyC, hC6]
    have hNew : J \ C ⊆ lows H := by
      intro z hz
      obtain ⟨hzJ, hzC⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hzJ with rfl | hzJ
      · exact hUL hx
      · rcases mem_insert.mp hzJ with rfl | hzJ
        · exact hUL hy
        · exact (hzC hzJ).elim
    have hLost : C \ J = ∅ := sdiff_eq_empty_iff_subset.mpr
      (fun z hz => mem_insert_of_mem (mem_insert_of_mem hz))
    have hToo := hNo J hJ hJ8 hNew
    rw [hLost, card_empty] at hToo
    omega
  have hU3 : U.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨Q, hQU, hQ4⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
    exact c.fourFree Q ⟨fun x hx y hy hxy => hUCl (hQU hx) (hQU hy) hxy, hQ4⟩
  have hFib5 (a : Fin 67) (ha : a ∈ C) : (fiber G C O a).card ≤ 5 := by
    let F := fiber G C O a
    have hTri : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
      intro T hTF hTri
      exact c.fourFree _ (hTri.insert (a := a) fun x hx => (fiber_contact (hTF hx)).2.symm)
    apply triangleFree_independentTwo_card_le_five hTri
    intro T hTF hT
    by_contra! hLarge
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hRF := hRT.trans hTF
    have hR := hT.mono (coe_subset.mpr hRT)
    have hPrivate (z : Fin 67) (hz : z ∈ R) : OrdinaryPrivateAt G C a z :=
      fiber_private (hRF hz) (mem_sdiff.mp (mem_filter.mp (hRF hz)).1).2
    let J := C.erase a ∪ R
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hxy hAdj
      rcases mem_union.mp hx with hxC | hxR <;> rcases mem_union.mp hy with hyC | hyR
      · exact hC (mem_of_mem_erase hxC) (mem_of_mem_erase hyC) hxy hAdj
      · exact (hPrivate y hyR).2.2 x (mem_of_mem_erase hxC) (ne_of_mem_erase hxC) hAdj.symm
      · exact (hPrivate x hxR).2.2 y (mem_of_mem_erase hyC) (ne_of_mem_erase hyC) hAdj
      · exact hR hxR hyR hxy hAdj
    have hDisj : Disjoint (C.erase a) R := disjoint_left.mpr fun x hxC hxR =>
      (hPrivate x hxR).1 (mem_of_mem_erase hxC)
    have hJ8 : J.card = 8 := by rw [show J = C.erase a ∪ R from rfl,
      card_union_of_disjoint hDisj, card_erase_of_mem ha, hC6, hR3]
    have hNew : J \ C ⊆ lows H := by
      intro z hz
      obtain ⟨hzJ, hzC⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hzJ with hzC' | hzR
      · exact (hzC (mem_of_mem_erase hzC')).elim
      · exact (mem_sdiff.mp (mem_filter.mp (hRF hzR)).1).1
    have hLost : C \ J ⊆ {a} := by
      intro z hz
      exact mem_singleton.mpr (by
        by_contra hNe
        exact (mem_sdiff.mp hz).2 (mem_union_left _ (mem_erase.mpr ⟨hNe, (mem_sdiff.mp hz).1⟩)))
    have hToo := hNo J hJ hJ8 hNew
    have hCount := card_le_card hLost
    rw [card_singleton] at hCount
    omega
  have hPrivate30 : P.card ≤ 30 := by
    have hSum := sum_le_sum (s := C) hFib5
    rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC6] at hSum
    exact hSum
  have hCountO : O.card = 51 + (C ∩ H).card := by
    have h1 := card_sdiff_add_card_inter (lows H) C
    have h2 := card_sdiff_add_card_inter C H
    have hEq : lows H ∩ C = C \ H := by ext x; simp [lows, and_comm]
    rw [c.low_size, hEq] at h1
    change O.card + (C \ H).card = 57 at h1
    omega
  have hCap (x : Fin 67) (hx : x ∈ C) : ordinaryContacts G (lows H) x ≤ 12 := by
    have hHit : 0 < ordinaryContacts G H x :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, (hOld x hx).1.symm⟩⟩
    have hPart := ordinary_degree_high_low_partition G H x
    have hDeg := c.degree x
    change ordinaryContacts G (lows H) x + ordinaryContacts G H x = G.degree x at hPart
    omega
  have hSumCap : (∑ x ∈ C, ordinaryContacts G (lows H) x) ≤ 72 := by
    simpa [hC6] using sum_le_sum hCap
  have hRows : 2 * O.card ≤
      (∑ x ∈ O, ordinaryContacts G C x) + 2 * U.card + P.card := by
    have hAt (x : Fin 67) (_ : x ∈ O) :
        2 ≤ ordinaryContacts G C x + (if ordinaryContacts G C x = 0 then 2 else 0) +
          (if ordinaryContacts G C x = 1 then 1 else 0) := by
      split <;> split <;> omega
    have hSum := sum_le_sum hAt
    simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hSum
    change O.card * 2 ≤ (∑ x ∈ O, ordinaryContacts G C x) + U.card * 2 + P.card at hSum
    omega
  have hXC : (∑ x ∈ O, ordinaryContacts G C x) ≤
      ∑ x ∈ C, ordinaryContacts G (lows H) x := by
    rw [ordinary_contacts_sum_comm G O C]
    exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ sdiff_subset)
  have hUEmpty : U = ∅ := by
    by_contra hUEmpty
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hUEmpty
    let Q := O.filter fun z => ¬ G.Adj x z
    have hMissing (a : Fin 67) (ha : a ∈ C) :
        G.IsClique (fiber G C Q a : Set (Fin 67)) := by
      intro y hy z hz hyz
      by_contra hNot
      obtain ⟨hyO, hxy⟩ := mem_filter.mp (mem_filter.mp hy).1
      obtain ⟨hzO, hxz⟩ := mem_filter.mp (mem_filter.mp hz).1
      have hyF : y ∈ fiber G C O a := mem_filter.mpr ⟨hyO, (mem_filter.mp hy).2⟩
      have hzF : z ∈ fiber G C O a := mem_filter.mpr ⟨hzO, (mem_filter.mp hz).2⟩
      have hxY : x ≠ y := by
        intro hEq
        subst y
        have hZero := (mem_filter.mp hx).2
        have hPos : 0 < ordinaryContacts G C x :=
          card_pos.mpr ⟨a, mem_filter.mpr (fiber_contact hy)⟩
        omega
      have hxZ : x ≠ z := by
        intro hEq
        subst z
        have hZero := (mem_filter.mp hx).2
        have hPos : 0 < ordinaryContacts G C x :=
          card_pos.mpr ⟨a, mem_filter.mpr (fiber_contact hz)⟩
        omega
      let J₀ := insert y (insert z (C.erase a))
      obtain ⟨hJ₀, hSize⟩ := swap_two hC ha (fiber_private hyF (mem_sdiff.mp hyO).2)
        (fiber_private hzF (mem_sdiff.mp hzO).2) hyz hNot
      let J := insert x J₀
      have hxJ₀ : x ∉ J₀ := fun h => (mem_insert.mp h).elim hxY (fun h =>
        (mem_insert.mp h).elim hxZ (fun h => (disjoint_left.mp hUC hx) (mem_of_mem_erase h)))
      have hJ : G.IsIndepSet J := indep_insert_of_misses hJ₀ (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · exact hxy
        · rcases mem_insert.mp hv with rfl | hv
          · exact hxz
          · exact hMiss x hx v (mem_of_mem_erase hv))
      have hJ8 : J.card = 8 := by
        change J₀.card = C.card + 1 at hSize
        rw [show J = insert x J₀ from rfl, card_insert_of_notMem hxJ₀, hSize, hC6]
      have hNew : J \ C ⊆ lows H := by
        intro v hv
        obtain ⟨hvJ, hvC⟩ := mem_sdiff.mp hv
        rcases mem_insert.mp hvJ with rfl | hvJ
        · exact hUL hx
        · rcases mem_insert.mp hvJ with rfl | hvJ
          · exact (mem_sdiff.mp hyO).1
          · rcases mem_insert.mp hvJ with rfl | hvJ
            · exact (mem_sdiff.mp hzO).1
            · exact (hvC (mem_of_mem_erase hvJ)).elim
      have hLost : C \ J ⊆ {a} := by
        intro v hv
        exact mem_singleton.mpr (by
          by_contra hNe
          exact (mem_sdiff.mp hv).2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.mpr ⟨hNe, (mem_sdiff.mp hv).1⟩)))))
      have hToo := hNo J hJ hJ8 hNew
      have hCard := card_le_card hLost
      rw [card_singleton] at hCard
      omega
    have hMissing12 : (oneContact G C Q).card ≤ 12 := by
      rw [← sum_fiber_sizes]
      simpa [hC6] using
        (sum_le_sum (s := C) fun a ha => fiber_card_le_two c.fourFree (hMissing a ha))
    have hEq : P.filter (fun z => ¬ G.Adj x z) = oneContact G C Q := by
      ext z
      simp only [P, Q, oneContact, mem_filter]
      tauto
    have hPart := card_filter_add_card_filter_not (s := P) (G.Adj x)
    rw [hEq] at hPart
    have hDisj : Disjoint (P.filter (G.Adj x)) (U.erase x) := disjoint_left.mpr fun z hz₁ hz₂ => by
      have hOne := (mem_filter.mp (mem_filter.mp hz₁).1).2
      have hZero := (mem_filter.mp (mem_of_mem_erase hz₂)).2
      omega
    have hSub : P.filter (G.Adj x) ∪ U.erase x ⊆ G.neighborFinset x := by
      intro z hz
      rw [G.mem_neighborFinset]
      rcases mem_union.mp hz with hz | hz
      · exact (mem_filter.mp hz).2
      · exact hUCl hx (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm
    have hBound := card_le_card hSub
    rw [card_union_of_disjoint hDisj, card_erase_of_mem hx, G.card_neighborFinset_eq_degree] at hBound
    have hPos : 0 < U.card := card_pos.mpr ⟨x, hx⟩
    have hDeg := c.degree x
    omega

  have hU0 : U.card = 0 := by simp [hUEmpty]
  have hCH : (C ∩ H).card = 0 := by
    rw [low_inter_empty hCL, card_empty]
  have hPrivateEq : P.card = 30 := by omega
  have hLowEq : (∑ x ∈ C, ordinaryContacts G (lows H) x) = 72 := by omega
  have hFiberSum : (∑ a ∈ C, (fiber G C O a).card) = ∑ _a ∈ C, (5 : Nat) := by
    rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC6]
    change P.card = 30
    exact hPrivateEq
  have hFiberEach := (sum_eq_sum_iff_of_le hFib5).mp hFiberSum
  have hAllLow (a : Fin 67) (ha : a ∈ C) : ordinaryContacts G (lows H) a = 12 := by
    have hAt := hCap a ha
    have hRest := sum_le_sum (s := C.erase a) (g := fun _ => 12)
      (fun v hv => hCap v (mem_of_mem_erase hv))
    rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hC6] at hRest
    have hDel := sum_erase_add C (ordinaryContacts G (lows H)) ha
    omega
  constructor
  · intro a ha
    exact hFiberEach a ha
  · intro a ha v hv hav
    have hTwo : 2 ≤ ordinaryContacts G H a := by
      have hSub : ({u, v} : Finset (Fin 67)) ⊆ H.filter (G.Adj a) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hu, (hOld a ha).1.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_of_mem_erase hv, hav⟩
      simpa [ordinaryContacts, card_pair (ne_of_mem_erase hv).symm] using card_le_card hSub
    have hPart := ordinary_degree_high_low_partition G H a
    change ordinaryContacts G (lows H) a + ordinaryContacts G H a = G.degree a at hPart
    have hBound := c.degree a
    have hFull := hAllLow a ha
    omega

open Classical in
/-- The six five-vertex private fibers needed for the final degree ledger. -/
theorem Context.ten_six_spoke_fiber_witness (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    ∃ (u : Fin 67) (C : Finset (Fin 67)), u ∈ H ∧
      C = (lows H).filter (Bare G u) ∧ C.card = 6 ∧
      (∀ a ∈ C, (fiber G C (lows H \ C) a).card = 5) ∧
      (∀ a ∈ C, ∀ v ∈ H.erase u, ¬ G.Adj a v) := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI10 : I.card = 10 := by have := hMax.card_eq; omega
  obtain ⟨u, huI, hu6⟩ := c.ten_maximum_selects_six_spokes hAlpha hSpokes hI hI10
  have hu : u ∈ H := (mem_inter.mp huI).2
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hStructure := c.ten_six_spoke_fiber_structure hAlpha hSpokes hu hC hC6 hCL hOld
  exact ⟨u, C, hu, rfl, hC6, hStructure⟩

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_six_spoke_fiber_witness
