import Order67TenHighThirteenRigidity

/-! Common bare neighbors of a nonadjacent pair of grade-ten highs. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.grade_ten_pair_adjacent (c : Context G H)
    (hAlpha : G.indepNum ≤ 11)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {x y : Fin 67} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
    (hx10 : bareDegree G x = 10) (hy10 : bareDegree G y = 10)
    (hy4 : spokes G H y ≤ 4) : G.Adj x y := by
  by_contra hNo
  let X := H.filter (Bare G x)
  let Y := H.filter (Bare G y)
  let T := X ∩ Y
  let C := (lows H).filter (Bare G x)
  let B := (univ : Finset (Fin 67)).filter (Bare G x)
  have hX : X.card + C.card = 10 := by
    have hPart := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) x
    rw [univ_inter] at hPart
    change C.card + X.card = bareDegree G x at hPart
    omega
  have hY : Y.card + spokes G H y = 10 := by
    have hPart := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) y
    rw [univ_inter] at hPart
    change spokes G H y + Y.card = bareDegree G y at hPart
    omega
  have hCut : X ∪ Y ⊆ (H.erase x).erase y := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨hvH, hxv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun hvy => hNo (hvy ▸ hxv.1),
        mem_erase.mpr ⟨hxv.1.ne.symm, hvH⟩⟩
    · obtain ⟨hvH, hyv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨hyv.1.ne.symm,
        mem_erase.mpr ⟨fun hvx => hNo (hvx ▸ hyv.1.symm), hvH⟩⟩
  have hUnion := card_le_card hCut
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, c.ten]
    at hUnion
  have hInter := card_union_add_card_inter X Y
  change (X ∪ Y).card + T.card = X.card + Y.card at hInter
  have hRetainedTotal : 8 ≤ C.card + T.card := by omega
  have hTH : T ⊆ H := fun v hv => (mem_filter.mp (mem_inter.mp hv).1).1
  have hSmall (v : Fin 67) (hv : v ∈ T) : spokes G H v ≤ 6 := by
    have hSevenMax := hSpoke v (hTH hv)
    by_contra! hNot
    have hGrade := hSeven v (hTH hv) (by omega)
    have hxv := (mem_filter.mp (mem_inter.mp hv).1).2
    have hyv := (mem_filter.mp (mem_inter.mp hv).2).2
    have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
      ⟨h.1.symm, fun ⟨z, hza, hzb⟩ => h.2 ⟨z, hzb, hza⟩⟩
    have hXY : ({x, y} : Finset (Fin 67)) ⊆ H.filter (Bare G v) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨hx, hSymm hxv⟩
      · rw [mem_singleton.mp ha]
        exact mem_filter.mpr ⟨hy, hSymm hyv⟩
    have hTwo := card_le_card hXY
    rw [card_pair hxy] at hTwo
    change 2 ≤ bareContacts G H v at hTwo
    have hPart := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) v
    have hSplit : spokes G H v + bareContacts G H v = bareDegree G v := by
      simpa [spokes, lows, bareDegree, bareContacts] using hPart
    omega
  have hCB : C ⊆ B := filter_subset_filter _ (subset_univ _)
  have hTB : T ⊆ B := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ x
  have hB10 : B.card = 10 := hx10
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 10 + m := by omega
  have hm : m ≤ 1 := by omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCpos : 2 ≤ C.card := by
    have hX8 := card_le_card (show X ⊆ (H.erase x).erase y from
      subset_union_left.trans hCut)
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, c.ten]
      at hX8
    omega
  have hLostC : (C \ I).card ≤ m := by
    exact (card_le_card (show C \ I ⊆ B \ I from fun v hv =>
      mem_sdiff.mpr ⟨hCB (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩)).trans hBounds.2.1
  have hCPart := card_sdiff_add_card_inter C I
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have hxI : x ∉ I := by
    intro hxI
    have hxv := (mem_filter.mp (mem_inter.mp hv).1).2.1
    exact hI hxI (mem_inter.mp hv).2 hxv.ne hxv
  have hContact : (C ∩ I).card ≤ bareContacts G (I \ H) x := by
    apply card_le_card
    intro v hv
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    obtain ⟨hvL, hxv⟩ := mem_filter.mp hvC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hvL).2⟩, hxv⟩
  have hTCount : (T ∩ I).card + (∑ v ∈ I ∩ H, spokes G H v) ≤ 7 * (I ∩ H).card := by
    have hTerm (v : Fin 67) (hv : v ∈ I ∩ H) :
        (if v ∈ T then 1 else 0) + spokes G H v ≤ 7 := by
      split
      · have := hSmall v (by assumption)
        omega
      · have := hSpoke v (mem_inter.mp hv).2
        omega
    have hSum := sum_le_sum hTerm
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
    have hEq : (I ∩ H).filter (· ∈ T) = T ∩ I := by
      ext v
      simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨⟨hvI, _⟩, hvT⟩ => ⟨hvT, hvI⟩,
        fun ⟨hvT, hvI⟩ => ⟨⟨hvI, hTH hvT⟩, hvT⟩⟩
    rw [hEq] at hSum
    simpa [Nat.mul_comm] using hSum
  have hDisjoint : Disjoint C T := disjoint_left.mpr fun v hvC hvT =>
    (mem_sdiff.mp (hCL hvC)).2 (hTH hvT)
  have hAll := card_sdiff_add_card_inter (C ∪ T) I
  rw [card_union_of_disjoint hDisjoint, union_inter_distrib_right,
    card_union_of_disjoint (hDisjoint.mono inter_subset_left inter_subset_left)] at hAll
  have hLost : ((C ∪ T) \ I).card ≤ m :=
    (card_le_card (show (C ∪ T) \ I ⊆ B \ I from fun v hv =>
      mem_sdiff.mpr ⟨union_subset hCB hTB (mem_sdiff.mp hv).1,
        (mem_sdiff.mp hv).2⟩)).trans hBounds.2.1
  have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hx, hxI⟩)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  interval_cases m <;> simp [hSize, rankFloor] at hFloor <;> omega

end

#print axioms Context.grade_ten_pair_adjacent

end Erdos151.Order67.TenHighThirteen
