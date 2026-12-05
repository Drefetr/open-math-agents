import Order67AtMostFiveHighCommon
import Order67AtMostFourHighVerifiedFloors

/-! Five high vertices cannot occur at ordinary independence nine. -/
namespace Erdos151.Order67.AtMostFiveHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.grade_nine_star (c : Context G H) (hAlpha : G.indepNum = 9)
    {v : Fin 67} (hv : bareDegree G v = 9) : H.erase v ⊆ univ.filter (Bare G v) := by
  let B := univ.filter (Bare G v)
  have hvH : v ∈ H := by
    by_contra h
    have hLow := c.lowGrade v h
    omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ v
  have hB9 : B.card = 9 := hv
  have hLocal := ordinary_local_of_maximum_independent hB (hB9.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  have hRank := c.raw_rank_cap (I := B)
  have hPart := card_sdiff_add_card_inter B H
  have hOut : v ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hContacts : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hCharge := single_le_sum (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hOut⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  rw [hContacts] at hCharge
  have hAtLeast : 4 ≤ (B ∩ H).card := by
    by_contra! hFew
    rw [hAlpha] at hRank
    omega
  have hSub : B ∩ H ⊆ H.erase v := fun x hx =>
    mem_erase.mpr ⟨fun h => hOut (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hCard : (H.erase v).card = 4 := by rw [card_erase_of_mem hvH, c.five]
  have hEq := eq_of_subset_of_card_le hSub (by omega)
  intro x hx
  exact (mem_inter.mp (hEq.symm ▸ hx)).1

open Classical in
theorem Context.grade_eight_at_nine (c : Context G H) (hAlpha : G.indepNum = 9) :
    ∀ v, bareDegree G v ≤ 8 := by
  intro v
  by_contra! hLarge
  have hvCap := bare_degree_le_independence_number G v
  have hv9 : bareDegree G v = 9 := by omega
  let B := univ.filter (Bare G v)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ v
  have hB9 : B.card = 9 := hv9
  have hStar := c.grade_nine_star hAlpha hv9
  have hvH : v ∈ H := by
    by_contra h
    have hLow := c.lowGrade v h
    omega
  have hvOut : v ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hEq : B ∩ H = H.erase v := by
    ext x
    exact ⟨fun hx => mem_erase.mpr ⟨fun h => hvOut (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩,
      fun hx => mem_inter.mpr ⟨hStar hx, mem_of_mem_erase hx⟩⟩
  have hBHigh : (B ∩ H).card = 4 := by rw [hEq, card_erase_of_mem hvH, c.five]
  have hLeaf (x : Fin 67) (hx : x ∈ B ∩ H) : bareDegree G x ≤ 8 := by
    by_contra! hBig
    have hCap := bare_degree_le_independence_number G x
    have hx9 : bareDegree G x = 9 := by omega
    have hX := c.grade_nine_star hAlpha hx9
    have hxLeaf : x ∈ H.erase v := hEq ▸ hx
    have hOther : ((H.erase v).erase x).card = 3 := by
      rw [card_erase_of_mem hxLeaf, card_erase_of_mem hvH, c.five]
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((H.erase v).erase x).card by omega)
    have hyX : y ∈ H.erase x :=
      mem_erase.mpr ⟨ne_of_mem_erase hy, mem_of_mem_erase (mem_of_mem_erase hy)⟩
    have hxy := (mem_filter.mp (hX hyX)).2.1
    exact hB (mem_inter.mp hx).1 (hStar (mem_of_mem_erase hy)) hxy.ne hxy
  have hLocal := ordinary_local_of_maximum_independent hB (hB9.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  have hCap := independent_bare_sum_high_low_cap c.lowGrade hLeaf
  have hPart := card_sdiff_add_card_inter B H
  have hContacts : bareContacts G B v = 9 := by
    change (B.filter (Bare G v)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hCharge := single_le_sum (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvOut⟩)
  rw [hContacts] at hCharge
  omega

open Classical in
private theorem Context.nine_high_rank (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hI9 : I.card = 9) : 3 ≤ (I ∩ H).card :=
  four_high_nine_set_has_three_of_grade_eight c.fourFree c.no14 hAlpha c.lowGrade (fun x _ => hGrade x) hI hI9

open Classical in
private theorem Context.all_highs_meet_low_eight (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8) :
    ∀ v ∈ H, 0 < ordinaryContacts G J v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hadj
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hadj⟩⟩
    omega
  have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  have hI := indep_insert_of_misses hJ hMiss
  have hCard : (insert v J).card = 9 := by rw [card_insert_of_notMem hvOut, hJ8]
  have hRank := c.nine_high_rank hAlpha hGrade hI hCard
  have hSub : insert v J ∩ H ⊆ {v} := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxJ
    · exact mem_singleton_self _
    · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
  have hCap := card_le_card hSub
  rw [card_singleton] at hCap
  omega

open Classical in
private theorem Context.sole_high_fiber_clique (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJL : J ⊆ lows H) (hJ8 : J.card = 8) {a : Fin 67} (ha : a ∈ J) :
    G.IsClique (fiber G J H a : Set (Fin 67)) := by
  intro x hx y hy hne
  by_contra hMiss
  have hxOut : x ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (mem_filter.mp hx).1
  have hyOut : y ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (mem_filter.mp hy).1
  let K := insert x (insert y (J.erase a))
  have ⟨hK, hCard⟩ := swap_two hJ ha (fiber_private hx hxOut) (fiber_private hy hyOut) hne hMiss
  have hK9 : K.card = 9 := hCard.trans (by rw [hJ8])
  have hSub : K ∩ H ⊆ {x, y} := by
    intro v hv
    obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvK with rfl | h
    · exact mem_insert_self _ _
    · rcases mem_insert.mp h with rfl | hJ'
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact ((mem_sdiff.mp (hJL (mem_of_mem_erase hJ'))).2 hvH).elim
  have hSmall := (card_le_card hSub).trans card_le_two
  have hRank : 3 ≤ (K ∩ H).card := c.nine_high_rank hAlpha hGrade hK hK9
  omega

open Classical in
private theorem Context.combined_fiber_cap (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJL : J ⊆ lows H) (hJ8 : J.card = 8) {a : Fin 67} (ha : a ∈ J)
    (hLowClique : G.IsClique (fiber G J (lows H \ J) a : Set (Fin 67))) :
    (fiber G J (lows H \ J) a).card + (fiber G J H a).card ≤ 2 := by
  let L := fiber G J (lows H \ J) a
  let U := fiber G J H a
  have hLCap : L.card ≤ 2 := fiber_card_le_two c.fourFree hLowClique
  have hUClique := c.sole_high_fiber_clique hAlpha hGrade hJ hJL hJ8 ha
  have hUCap : U.card ≤ 2 := fiber_card_le_two c.fourFree hUClique
  have approach (u : Fin 67) (hu : u ∈ U) (l : Fin 67) (hl : l ∈ L) : G.Adj u l :=
    low_holder_seen hJ hJL hJ8 ha hu hl (fun K hKL hK hK8 _ =>
      c.all_highs_meet_low_eight hAlpha hGrade hK hKL hK8 u (mem_filter.mp hu).1)
  have hNeedLow (h : 1 < L.card) : U.card = 0 := by
    by_contra hPos
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp h
    exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      (hLowClique hx hy hne) (fiber_contact hu).2 (approach u hu x hx) (approach u hu y hy)
  have hNeedHigh (h : 1 < U.card) : L.card = 0 := by
    by_contra hPos
    obtain ⟨l, hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp h
    exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      (hUClique hx hy hne) (fiber_contact hl).2 (approach x hx l hl).symm (approach y hy l hl).symm
  change L.card + U.card ≤ 2
  by_cases hL : 1 < L.card
  · have h := hNeedLow hL
    omega
  · by_cases hU : 1 < U.card
    · have h := hNeedHigh hU
      omega
    · omega

open Classical in
private theorem Context.low_eight_at_most_four_contacts (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hJL : J ⊆ lows H) (hJ8 : J.card = 8) :
    ∀ v ∈ H, ordinaryContacts G J v ≤ 4 := by
  let F := oneContact G J (lows H \ J)
  let S := oneContact G J H
  obtain ⟨hFib, hLow⟩ := c.low_eight_fibers hJ hJL hJ8
    (fun _ hKL hK => nine_independence_low_set_card_le_eight c.fourFree c.no14 hAlpha c.lowGrade hK hKL)
  have hCombined : F.card + S.card ≤ 16 := by
    have h := sum_le_sum (s := J) (fun a ha => c.combined_fiber_cap hAlpha hGrade hJ hJL hJ8 ha (hFib a ha))
    rw [sum_add_distrib, sum_fiber_sizes G J (lows H \ J), sum_fiber_sizes G J H,
      sum_const, smul_eq_mul, hJ8] at h
    exact h
  have hMeet := c.all_highs_meet_low_eight hAlpha hGrade hJ hJL hJ8
  intro v hv
  by_contra! hLarge
  let cnt := ordinaryContacts G J
  change 4 + (∑ x ∈ H, cnt x) ≤ F.card at hLow
  change 4 < cnt v at hLarge
  have hTerm (x : Fin 67) (hx : x ∈ H.erase v) :
      2 ≤ cnt x + (if cnt x = 1 then 1 else 0) := by
    have hPos := hMeet x (mem_of_mem_erase hx)
    change 0 < cnt x at hPos
    split <;> omega
  have hOthers := sum_le_sum (s := H.erase v) hTerm
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hOthers
  have hF : (H.erase v).filter (fun x => cnt x = 1) = S := by
    ext x
    simp only [S, oneContact, mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hx, hx1⟩
      refine ⟨⟨?_, hx⟩, hx1⟩
      intro he
      subst x
      have hvOne : cnt v = 1 := hx1
      omega
  rw [card_erase_of_mem hv, c.five, hF] at hOthers
  have hSplit := sum_erase_add H cnt hv
  omega

open Classical in
theorem Context.six_spokes_at_nine (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) : ∀ u ∈ H, spokes G H u ≤ 6 := by
  intro u hu
  by_contra! hLarge
  let B := (lows H).filter (Bare G u)
  obtain ⟨C, hCB, hC7⟩ := exists_subset_card_eq (show 7 ≤ B.card by
    change 7 ≤ spokes G H u
    omega)
  have hCL := hCB.trans (filter_subset _ _)
  have hC := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCB)
  obtain ⟨J, hJL, hJ, hJCard, hLost⟩ := c.low_seven_enlarges hC hCL hC7
  have hJ8 : J.card = 8 := hJCard.trans (by rw [hC7])
  have hPart := card_sdiff_add_card_inter C J
  have hSub : C ∩ J ⊆ J.filter (G.Adj u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (hCB (mem_inter.mp hx).1)).2.1⟩
  have hLower := card_le_card hSub
  have hUpper := c.low_eight_at_most_four_contacts hAlpha hGrade hJ hJL hJ8 u hu
  change (J.filter (G.Adj u)).card ≤ 4 at hUpper
  omega

open Classical in
private theorem triples_have_unavoidable_vertex {X : Finset (Fin 67)}
    (hH5 : H.card = 5) (hXH : X ⊆ H) (hX3 : X.card = 3)
    (hCross : ∀ y ∈ H \ X, 2 ≤ bareContacts G X y) :
    ∃ x ∈ H, ∀ Y ⊆ H, G.IsIndepSet Y → Y.card = 3 → x ∈ Y := by
  let O := H \ X
  have hO2 : O.card = 2 := by rw [show O = H \ X by rfl, card_sdiff_of_subset hXH, hH5, hX3]
  by_cases hOther : ∃ Y ⊆ H, G.IsIndepSet Y ∧ Y.card = 3 ∧ Y ≠ X
  · have split (Y : Finset (Fin 67)) (hYH : Y ⊆ H) (hInd : G.IsIndepSet Y)
        (hY3 : Y.card = 3) (hYX : Y ≠ X) : Y \ X = O ∧ (Y ∩ X).card = 1 := by
      have hNot : ¬ Y ⊆ X := fun h => hYX (eq_of_subset_of_card_le h (by omega))
      obtain ⟨y, hyY, hyX⟩ := not_subset.mp hNot
      have hyO := mem_sdiff.mpr ⟨hYH hyY, hyX⟩
      let M := X.filter (Bare G y)
      have hM : 2 ≤ M.card := hCross y hyO
      have hS : Y ∩ X ⊆ X \ M := by
        intro z hz
        obtain ⟨hzY, hzX⟩ := mem_inter.mp hz
        exact mem_sdiff.mpr ⟨hzX, fun h => let hb := (mem_filter.mp h).2; hInd hyY hzY hb.1.ne hb.1⟩
      have hSmall := card_le_card hS
      rw [card_sdiff_of_subset (filter_subset _ _ : M ⊆ X), hX3] at hSmall
      change (Y ∩ X).card ≤ 3 - M.card at hSmall
      have hPart := card_sdiff_add_card_inter Y X
      have hYO : Y \ X ⊆ O := fun z hz => mem_sdiff.mpr ⟨hYH (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
      have hCard := card_le_card hYO
      exact ⟨eq_of_subset_of_card_le hYO (by omega), by omega⟩
    obtain ⟨Y, hYH, hInd, hY3, hYX⟩ := hOther
    obtain ⟨hYO, hYXCard⟩ := split Y hYH hInd hY3 hYX
    obtain ⟨x, hxYX⟩ := card_pos.mp (show 0 < (Y ∩ X).card by omega)
    have hxX := (mem_inter.mp hxYX).2
    refine ⟨x, hXH hxX, ?_⟩
    intro Z hZH hZ hZ3
    by_cases hZX : Z = X
    · exact hZX.symm ▸ hxX
    obtain ⟨hZO, hZXCard⟩ := split Z hZH hZ hZ3 hZX
    obtain ⟨z, hzZX⟩ := card_pos.mp (show 0 < (Z ∩ X).card by omega)
    obtain ⟨u, huO⟩ := card_pos.mp (show 0 < O.card by omega)
    have huY : u ∈ Y := (mem_sdiff.mp (hYO.symm ▸ huO)).1
    have huZ : u ∈ Z := (mem_sdiff.mp (hZO.symm ▸ huO)).1
    let M := X.filter (Bare G u)
    have hM : 2 ≤ M.card := hCross u huO
    have hSmall : (X \ M).card ≤ 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _ : M ⊆ X), hX3]
      change 3 - M.card ≤ 1
      omega
    have hx : x ∈ X \ M := mem_sdiff.mpr ⟨hxX, fun h =>
      let hb := (mem_filter.mp h).2; hInd huY (mem_inter.mp hxYX).1 hb.1.ne hb.1⟩
    have hz : z ∈ X \ M := mem_sdiff.mpr ⟨(mem_inter.mp hzZX).2, fun h =>
      let hb := (mem_filter.mp h).2; hZ huZ (mem_inter.mp hzZX).1 hb.1.ne hb.1⟩
    have he := card_le_one.mp hSmall x hx z hz
    exact he.symm ▸ (mem_inter.mp hzZX).1
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
    refine ⟨x, hXH hx, ?_⟩
    intro Y hY hInd hY3
    have he : Y = X := by
      by_contra h
      exact hOther ⟨Y, hY, hInd, hY3, h⟩
    exact he.symm ▸ hx

open Classical in
private theorem Context.nine_exact_high_rank (c : Context G H) (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v, bareDegree G v ≤ 8) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    (I ∩ H).card = 3 ∧ ∀ y ∈ H \ I, 2 ≤ bareContacts G (I ∩ H) y := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  change 52 ≤ effective G I at hFloor
  have hRank := c.nine_high_rank hAlpha hGrade hI hI9
  have hCap := c.effective_shortage_cap hI (fun x hx => hSpokes x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hOmit := c.high_partition I
  have hX3 : (I ∩ H).card = 3 := by omega
  refine ⟨hX3, ?_⟩
  intro y hy
  have hTerm := single_le_sum (f := fun y => 2 - bareContacts G (I ∩ H) y)
    (fun _ _ => Nat.zero_le _) hy
  omega

open Classical in
theorem Context.independence_nine_impossible (c : Context G H) (hAlpha : G.indepNum = 9) : False := by
  have hGrade := c.grade_eight_at_nine hAlpha
  have hSpokes := c.six_spokes_at_nine hAlpha hGrade
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI9 := hMax.card_eq.trans hAlpha
  obtain ⟨hX3, hCross⟩ := c.nine_exact_high_rank hAlpha hGrade hSpokes hMax.isIndepSet hI9
  let X := I ∩ H
  have hO : H \ X = H \ I := by
    ext v
    simp only [X, mem_sdiff, mem_inter]
    tauto
  have hCross' : ∀ y ∈ H \ X, 2 ≤ bareContacts G X y := by
    rw [hO]
    exact hCross
  obtain ⟨u, hu, hAlways⟩ := triples_have_unavoidable_vertex c.five inter_subset_right hX3 hCross'
  let B := univ.filter (Bare G u)
  obtain ⟨C, hCB, hC6⟩ := exists_subset_card_eq (show 6 ≤ B.card from c.highGrade u hu)
  have hC := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hCB)
  have hCAdj (x : Fin 67) (hx : x ∈ C) : G.Adj u x := (mem_filter.mp (hCB hx)).2.1
  obtain ⟨J, hJ, hJ9, huJ⟩ := six_independent_neighbors_force_avoiding_nine
    c.fourFree c.degree hC hC6 hCAdj
  have hJ3 := (c.nine_exact_high_rank hAlpha hGrade hSpokes hJ hJ9).1
  exact huJ (mem_inter.mp (hAlways (J ∩ H) inter_subset_right
    (hJ.mono (coe_subset.mpr inter_subset_left)) hJ3)).1

#print axioms Context.independence_nine_impossible

end
end Erdos151.Order67.AtMostFiveHigh
