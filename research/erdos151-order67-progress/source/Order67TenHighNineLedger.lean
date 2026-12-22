import Order67NineHighNineGrades

/-! The ordinary private-fiber bounds for the 58-vertex induced row. -/
namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
theorem retained_anchor_induced_enlargement_58 {G : SimpleGraph (Fin 67)}
    {K A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK58 : K.card = 58) (hA : G.IsIndepSet A)
    (hAK : A ⊆ K) (hA7 : A.card = 7) (huA : u ∈ A)
    (hCenter : ordinaryContacts G K u ≤ 8)
    (hOther : ∀ x ∈ A.erase u, ordinaryContacts G K x ≤ 12) :
    ∃ J : Finset (Fin 67), J ⊆ K ∧ G.IsIndepSet J ∧ J.card = 8 ∧
      u ∈ J ∧ (A \ J).card ≤ 1 := by
  by_contra hNo
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y := by
      intro hxy
      have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    have hxOut := (mem_sdiff.mp hx).2
    have hSub : A \ insert x A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNo ⟨insert x A, insert_subset (mem_sdiff.mp hx).1 hAK,
      indep_insert_of_misses hA hMiss, by rw [card_insert_of_notMem hxOut, hA7],
      mem_insert_of_mem huA, by simp [hSub]⟩
  have hFiber (a : Fin 67) (ha : a ∈ A.erase u) :
      G.IsClique (fiber G A (K \ A) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut := (mem_sdiff.mp (mem_filter.mp hy).1).2
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA (mem_of_mem_erase ha) (fiber_private hx hxOut)
      (fiber_private hy hyOut) hxy hMiss
    have hJK : J ⊆ K := insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
      (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hAK))
    have huJ : u ∈ J := mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huA⟩))
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    change J.card = A.card + 1 at hSize
    exact hNo ⟨J, hJK, hJ, by omega, huJ, by simpa using card_le_card hLost⟩
  have hInc := induced_incidence_bound hA hAK hDom
  have hCenterFiber : (fiber G A (K \ A) u).card ≤ ordinaryContacts G K u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
  have hOtherFiber (a : Fin 67) (ha : a ∈ A.erase u) : (fiber G A (K \ A) a).card ≤ 2 :=
    fiber_card_le_two hG (hFiber a ha)
  have hPrivate : (oneContact G A (K \ A)).card ≤ 20 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := A.erase u) hOtherFiber
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (fun x => (fiber G A (K \ A) x).card) huA
    omega
  have hTotal : (∑ x ∈ A, ordinaryContacts G K x) ≤ 80 := by
    have hErase := sum_le_sum (s := A.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (ordinaryContacts G K) huA
    omega
  omega

open Classical in
theorem sum_ordinary_contacts_comm {G : SimpleGraph (Fin 67)} (S T : Finset (Fin 67)) :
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

open Classical in
/-- An induced eight with at most 87 internal contacts and degree sum 101
forces too many single-contact excluded highs even after private rotations. -/
theorem induced_eight_58_private_singleton_impossible
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {p : Fin 67}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hK58 : K.card = 58) (hKComp : K = univ \ D) (hD9 : D.card = 9)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hInternal : (∑ x ∈ J, ordinaryContacts G K x) ≤ 87)
    (hDegree : (∑ x ∈ J, G.degree x) ≤ 101)
    (hMeet : ∀ v ∈ D, 0 < ordinaryContacts G J v)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p)
    (hSeen : ∀ a ∈ J, ∀ v ∈ fiber G J D a, ∀ x ∈ fiber G J (K \ J) a, G.Adj v x) : False := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have := hMax T hTK hT
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hIncidence := induced_incidence_bound hJ hJK hDom
  have hDis : Disjoint D K := disjoint_left.mpr (by
    intro v hvD hvK
    rw [hKComp] at hvK
    exact (mem_sdiff.mp hvK).2 hvD)
  have hSplit : (∑ x ∈ J, ordinaryContacts G K x) + (∑ v ∈ D, ordinaryContacts G J v) =
      ∑ x ∈ J, G.degree x := by
    rw [← sum_ordinary_contacts_comm J D, hKComp, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  let P := fun a => fiber G J (K \ J) a
  let Q := fun a => fiber G J D a
  have hP (a : Fin 67) (ha : a ∈ J) : (P a).card ≤ 2 := fiber_card_le_two hG (hFib a ha)
  have hQIndCard (a : Fin 67) (ha : a ∈ J) :
      ∀ T ⊆ Q a, G.IsIndepSet T → T.card ≤ 2 := by
    intro T hTQ hT
    by_contra! hLarge
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hRQ := hRT.trans hTQ
    have hR := hT.mono (coe_subset.mpr hRT)
    have hRD : R ⊆ D := fun x hx => (mem_filter.mp (hRQ hx)).1
    have hRNotJ (v : Fin 67) (hv : v ∈ R) : v ∉ J :=
      fun h => (disjoint_left.mp hDis) (hRD hv) (hJK h)
    let V := J.erase a ∪ R
    have hV : G.IsIndepSet V := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
      · exact (fiber_private (hRQ hy) (hRNotJ y hy)).2.2 x (mem_of_mem_erase hx)
          (ne_of_mem_erase hx) hEdge.symm
      · exact (fiber_private (hRQ hx) (hRNotJ x hx)).2.2 y (mem_of_mem_erase hy)
          (ne_of_mem_erase hy) hEdge
      · exact hR hx hy hxy hEdge
    have hDisR : Disjoint (J.erase a) R := disjoint_left.mpr fun x hx hy => hRNotJ x hy (mem_of_mem_erase hx)
    have hSize : V.card = 10 := by
      dsimp [V]
      rw [card_union_of_disjoint hDisR, card_erase_of_mem ha, hJ8, hR3]
    have := hV.card_le_indepNum
    omega
  have hQFive (a : Fin 67) (ha : a ∈ J) : (Q a).card ≤ 5 := by
    have hTri : G.CliqueFreeOn (Q a : Set (Fin 67)) 3 := by
      intro T hTQ hTC
      exact hG _ (hTC.insert (a := a) fun x hx => (fiber_contact (hTQ hx)).2.symm)
    exact triangleFree_independentTwo_card_le_five hTri (hQIndCard a ha)
  have hWeight (a : Fin 67) (ha : a ∈ J) : 5 * (P a).card + 2 * (Q a).card ≤ 10 := by
    have hPCap := hP a ha
    by_cases hZero : (P a).card = 0
    · have := hQFive a ha
      omega
    · by_cases hTwo : (P a).card = 2
      · have hQZero : (Q a).card = 0 := by
          by_contra! hPositive
          obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hPositive)
          obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (P a).card by omega)
          exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
            (hFib a ha hx hy hxy) (fiber_contact hv).2 (hSeen a ha v hv x hx) (hSeen a ha v hv y hy)
        omega
      · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hZero)
        have hI : G.IsIndepSet (Q a) := by
          intro v hv w hw _ hEdge
          exact four_clique_absurd hG (fiber_contact hv).2.symm (fiber_contact hw).2.symm hEdge
            (fiber_contact hx).2 (hSeen a ha v hv x hx).symm (hSeen a ha w hw x hx).symm
        have := hQIndCard a ha (Q a) Subset.rfl hI
        omega
  have hWeighted := sum_le_sum (s := J) hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hJ8] at hWeighted
  change 5 * (∑ a ∈ J, (fiber G J (K \ J) a).card) +
    2 * (∑ a ∈ J, (fiber G J D a).card) ≤ _ at hWeighted
  rw [sum_fiber_sizes, sum_fiber_sizes] at hWeighted
  have hEach (v : Fin 67) (hv : v ∈ D.erase p) :
      2 ≤ ordinaryContacts G J v + (if ordinaryContacts G J v = 1 then 1 else 0) := by
    have := hMeet v (mem_of_mem_erase hv)
    split <;> omega
  have hOthers := sum_le_sum (s := D.erase p) hEach
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hOthers
  have hFiltered : (D.erase p).filter (fun v => ordinaryContacts G J v = 1) = oneContact G J D := by
    ext v
    simp only [oneContact, mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hvD, hvOne⟩
      exact ⟨⟨fun h => by subst v; omega, hvD⟩, hvOne⟩
  rw [card_erase_of_mem hpD, hD9, hFiltered] at hOthers
  have hTotal := sum_erase_add D (ordinaryContacts G J) hpD
  omega

#print axioms retained_anchor_induced_enlargement_58
#print axioms induced_eight_58_private_singleton_impossible

end Erdos151.Order67
