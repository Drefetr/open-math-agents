import Order67ThirteenHighTenSevenGradeEightPrivateLower
import Order67TenAnchorLinkCaps

/-!
# Thirteen highs at independence ten: private-fiber slots at `A = C_v + u`

This module proves the low-side slot facts for the independent eight-set `A` of a
`(7,8)` seven-spoke high `v`:

* two low ordinary private vertices at an anchor are adjacent, so the low private
  fiber has at most two vertices;
* a low private vertex and a high private vertex at the same anchor are adjacent.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private swap_two ordinaryContacts fiber_card_le_two
  four_clique_absurd)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A bare-degree sum bound with coefficient nine. -/
theorem thirteen_ten_bare_sum_le_nine
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (K : Finset (Fin 67)) :
    (∑ v ∈ K, bareDegree G v) ≤ 9 * (K ∩ H).card + 5 * (K \ H).card := by
  have hHighSum : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 9 * (K ∩ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K ∩ H) (fun v hv => hB v (mem_inter.mp hv).2)
  have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  omega

open Classical in
/-- An independent nine-set of width at most one that keeps at least six bare
contacts to `v` is impossible. -/
theorem thirteen_ten_nine_impossible_w1_k6
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hvJ : v ∉ J) (hWidth : (J ∩ H).card ≤ 1) (hKeep : 6 ≤ bareContacts G J v) :
    False := by
  have hcard : (J \ H).card + (J ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]; exact hJ9
  have hBsum := thirteen_ten_bare_sum_le_nine hLow hB J
  have hNonlocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hSumEq : effective G J + (∑ z ∈ univ \ J, (bareContacts G J z - 2)) =
        ∑ y ∈ J, bareDegree G y := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change (∑ y ∈ J, bareDegree G y) = effective G J +
        ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hRaw
      exact hRaw.symm
    have hCharge := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    have hex : 4 ≤ ∑ z ∈ univ \ J, (bareContacts G J z - 2) := by omega
    have hEff : effective G J ≤ 45 := by omega
    have h52 : 52 ≤ 45 := le_trans hFloor hEff
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hJ9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 3 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hKeepK : 5 ≤ bareContacts G K v := by
    have hKeepJ' : 6 ≤ (J.filter (Bare G v)).card := hKeep
    have hsub : (J.filter (Bare G v)) ∩ K ⊆ K.filter (Bare G v) := fun y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩
    have hlost : ((J.filter (Bare G v)) \ K).card ≤ 1 := by
      have hsub2 : (J.filter (Bare G v)) \ K ⊆ J \ K := fun y hy =>
        mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩
      exact (card_le_card hsub2).trans hStep.lost
    have hpart := card_sdiff_add_card_inter (J.filter (Bare G v)) K
    have hinter : ((J.filter (Bare G v)) ∩ K).card ≤ (K.filter (Bare G v)).card :=
      card_le_card hsub
    change 5 ≤ (K.filter (Bare G v)).card
    omega
  have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hK10
  have hBsumK := thirteen_ten_bare_sum_le_nine hLow hB K
  have huK : v ∉ K := by
    intro hvK
    obtain ⟨c, hc'⟩ := card_pos.mp (by
      simpa [bareContacts] using (show 0 < bareContacts G K v by omega))
    exact hK hvK (mem_filter.mp hc').1 (mem_filter.mp hc').2.1.ne (mem_filter.mp hc').2.1
  have hSumEqK : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) =
      ∑ y ∈ K, bareDegree G y := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ y ∈ K, bareDegree G y) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
    exact hRaw.symm
  have hChargeK := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huK⟩)
  have hexK : 3 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by omega
  have hEffK : effective G K ≤ 59 := by omega
  have h63 : 63 ≤ 59 := le_trans hFloorK hEffK
  omega

#print axioms thirteen_ten_nine_impossible_w1_k6

open Classical in
/-- An independent nine-set of width at most two that keeps at least seven bare
contacts to `v` is impossible. -/
theorem thirteen_ten_nine_impossible_w2_k7
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hvJ : v ∉ J) (hWidth : (J ∩ H).card ≤ 2) (hKeep : 7 ≤ bareContacts G J v) :
    False := by
  have hcard : (J \ H).card + (J ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]; exact hJ9
  have hBsum := thirteen_ten_bare_sum_le_nine hLow hB J
  have hNonlocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hSumEq : effective G J + (∑ z ∈ univ \ J, (bareContacts G J z - 2)) =
        ∑ y ∈ J, bareDegree G y := by
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change (∑ y ∈ J, bareDegree G y) = effective G J +
        ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hRaw
      exact hRaw.symm
    have hCharge := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    have hex : 5 ≤ ∑ z ∈ univ \ J, (bareContacts G J z - 2) := by omega
    have hEff : effective G J ≤ 48 := by omega
    have h52 : 52 ≤ 48 := le_trans hFloor hEff
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hJ9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hKeepK : 6 ≤ bareContacts G K v := by
    have hKeepJ' : 7 ≤ (J.filter (Bare G v)).card := hKeep
    have hsub : (J.filter (Bare G v)) ∩ K ⊆ K.filter (Bare G v) := fun y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩
    have hlost : ((J.filter (Bare G v)) \ K).card ≤ 1 := by
      have hsub2 : (J.filter (Bare G v)) \ K ⊆ J \ K := fun y hy =>
        mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩
      exact (card_le_card hsub2).trans hStep.lost
    have hpart := card_sdiff_add_card_inter (J.filter (Bare G v)) K
    have hinter : ((J.filter (Bare G v)) ∩ K).card ≤ (K.filter (Bare G v)).card :=
      card_le_card hsub
    change 6 ≤ (K.filter (Bare G v)).card
    omega
  have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hK10
  have hBsumK := thirteen_ten_bare_sum_le_nine hLow hB K
  have huK : v ∉ K := by
    intro hvK
    obtain ⟨c, hc'⟩ := card_pos.mp (by
      simpa [bareContacts] using (show 0 < bareContacts G K v by omega))
    exact hK hvK (mem_filter.mp hc').1 (mem_filter.mp hc').2.1.ne (mem_filter.mp hc').2.1
  have hSumEqK : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) =
      ∑ y ∈ K, bareDegree G y := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ y ∈ K, bareDegree G y) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
    exact hRaw.symm
  have hChargeK := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huK⟩)
  have hexK : 4 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by omega
  have hEffK : effective G K ≤ 62 := by omega
  have h63 : 63 ≤ 62 := le_trans hFloorK hEffK
  omega

#print axioms thirteen_ten_nine_impossible_w2_k7

open Classical in
/-- An independent ten-set of width at most four that keeps at least six bare
contacts to `v` is impossible. -/
theorem thirteen_ten_ten_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hvJ : v ∉ J) (hWidth : (J ∩ H).card ≤ 4) (hKeep : 6 ≤ bareContacts G J v) :
    False := by
  have hLocal : OrdinaryLocal G J :=
    ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hJ hLocal hJ10
  have hcard : (J \ H).card + (J ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hJ10
  have hBsum := thirteen_ten_bare_sum_le_nine hLow hB J
  have hSumEq : effective G J + (∑ z ∈ univ \ J, (bareContacts G J z - 2)) =
      ∑ y ∈ J, bareDegree G y := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ y ∈ J, bareDegree G y) = effective G J +
      ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hRaw
    exact hRaw.symm
  have hCharge := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
  have hex : 4 ≤ ∑ z ∈ univ \ J, (bareContacts G J z - 2) := by omega
  have hEff : effective G J ≤ 62 := by omega
  have h63 : 63 ≤ 62 := le_trans hFloor hEff
  omega

#print axioms thirteen_ten_ten_impossible

open Classical in
/-- The low private fiber at an anchor of `A` is a clique, and every low private
vertex is adjacent to every high private vertex at the same anchor. -/
theorem thirteen_ten_seven_spoke_grade_eight_low_slots
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hb : bareDegree G v = 8) (huv : Bare G v u) :
    let A := univ.filter (Bare G v)
    (∀ a ∈ A, G.IsClique (fiber G A (lows H \ A) a : Set (Fin 67))) ∧
      (∀ a ∈ A, ∀ x ∈ fiber G A (lows H \ A) a, ∀ y ∈ fiber G A (H \ A) a,
        x ≠ y → G.Adj x y) := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hbc : bareContacts G H v = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hAH : A ∩ H = {u} := by
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext y
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
    rw [hw] at huMem
    have huw : u = w := mem_singleton.mp huMem
    rw [hw, ← huw]
  have hEraseWidth (a : Fin 67) (ha : a ∈ A) : ((A.erase a) ∩ H).card ≤ 1 := by
    have hsub : (A.erase a) ∩ H ⊆ A ∩ H := fun z hz =>
      mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have := card_le_card hsub
    rw [hAH] at this
    simpa using this
  have hLowAdj (a : Fin 67) (ha : a ∈ A) {x y : Fin 67}
      (hx : x ∈ fiber G A (lows H \ A) a) (hy : y ∈ fiber G A (lows H \ A) a)
      (hxy : x ≠ y) : G.Adj x y := by
    by_contra hNA
    have hxOut : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hxPriv : OrdinaryPrivateAt G A a x := fiber_private hx hxOut
    have hyPriv : OrdinaryPrivateAt G A a y := fiber_private hy hyOut
    have hxLow : x ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
    have hyLow : y ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).2
    let I := insert x (insert y (A.erase a))
    obtain ⟨hI, hSize⟩ := swap_two hAind ha hxPriv hyPriv hxy hNA
    change G.IsIndepSet I at hI
    change I.card = A.card + 1 at hSize
    have hI9 : I.card = 9 := by omega
    have hIwidth : (I ∩ H).card ≤ 1 := by
      have hsub : I ∩ H ⊆ (A.erase a) ∩ H := by
        intro z hz
        obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with h' | hzI
        · exact absurd hzH (h' ▸ hxLow)
        rcases mem_insert.mp hzI with h'' | hzI
        · exact absurd hzH (h'' ▸ hyLow)
        · exact mem_inter.mpr ⟨hzI, hzH⟩
      exact (card_le_card hsub).trans (hEraseWidth a ha)
    have hvNotI : v ∉ I := by
      intro h
      rcases mem_insert.mp h with h' | h'
      · exact hxLow (h' ▸ hv)
      rcases mem_insert.mp h' with h'' | h''
      · exact hyLow (h'' ▸ hv)
      · exact hvA (mem_of_mem_erase h'')
    have hKeep : 6 ≤ bareContacts G I v := by
      have hsub : A.erase a ⊆ I.filter (Bare G v) := fun z hz =>
        mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
          (mem_filter.mp (mem_of_mem_erase hz)).2⟩
      have := card_le_card hsub
      rw [card_erase_of_mem ha, hA8] at this
      change 6 ≤ (I.filter (Bare G v)).card
      omega
    exact thirteen_ten_nine_impossible_w1_k6 hG hNo14 hAlpha hLow hB hI hI9 hvNotI hIwidth hKeep
  refine ⟨?_, ?_⟩
  · intro a ha
    intro x hx y hy hxy
    exact hLowAdj a ha hx hy hxy
  · intro a ha x hx y hy hxy
    by_contra hNA
    have hxOut : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hxPriv : OrdinaryPrivateAt G A a x := fiber_private hx hxOut
    have hyPriv : OrdinaryPrivateAt G A a y := fiber_private hy hyOut
    have hxLow : x ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
    let I := insert x (insert y (A.erase a))
    obtain ⟨hI, hSize⟩ := swap_two hAind ha hxPriv hyPriv hxy hNA
    change G.IsIndepSet I at hI
    change I.card = A.card + 1 at hSize
    have hI9 : I.card = 9 := by omega
    have hIwidth : (I ∩ H).card ≤ 2 := by
      have hsub : I ∩ H ⊆ insert y ((A.erase a) ∩ H) := by
        intro z hz
        obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with h' | hzI
        · exact absurd hzH (h' ▸ hxLow)
        rcases mem_insert.mp hzI with h'' | hzI
        · rw [h'']
          exact mem_insert_self y ((A.erase a) ∩ H)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hzI, hzH⟩)
      have hins : (insert y ((A.erase a) ∩ H)).card ≤ ((A.erase a) ∩ H).card + 1 :=
        card_insert_le y ((A.erase a) ∩ H)
      have := card_le_card hsub
      have herase := hEraseWidth a ha
      omega
    have hvNotI : v ∉ I := by
      have hyNotV : y ≠ v := by
        intro h
        subst y
        have hAll : A.filter (G.Adj v) = A :=
          filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2.1)
        have hpy := (mem_filter.mp hy).2
        rw [hAll] at hpy
        have hcard1 : A.card = 1 := by rw [hpy, card_singleton]
        omega
      intro h
      rcases mem_insert.mp h with h' | h'
      · exact hxLow (h' ▸ hv)
      rcases mem_insert.mp h' with h'' | h''
      · exact hyNotV h''.symm
      · exact hvA (mem_of_mem_erase h'')
    have hKeep : 7 ≤ bareContacts G I v := by
      have hsub : A.erase a ⊆ I.filter (Bare G v) := fun z hz =>
        mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
          (mem_filter.mp (mem_of_mem_erase hz)).2⟩
      have := card_le_card hsub
      rw [card_erase_of_mem ha, hA8] at this
      change 7 ≤ (I.filter (Bare G v)).card
      omega
    exact thirteen_ten_nine_impossible_w2_k7 hG hNo14 hAlpha hLow hB hI hI9 hvNotI hIwidth hKeep

#print axioms thirteen_ten_seven_spoke_grade_eight_low_slots

open Classical in
/-- The high-side slot capacities at the anchors of `A`. -/
theorem thirteen_ten_seven_spoke_grade_eight_high_slots
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hb : bareDegree G v = 8) (huv : Bare G v u) :
    let A := univ.filter (Bare G v)
    (∀ a ∈ A, (fiber G A (lows H \ A) a).card ≤ 2) ∧
      (∀ a ∈ A, (fiber G A (lows H \ A) a).card = 2 →
        (fiber G A (H \ A) a).card = 0) ∧
      (∀ a ∈ A, (fiber G A (lows H \ A) a).card = 1 →
        (fiber G A (H \ A) a).card ≤ 2) ∧
      (∀ a ∈ A, (fiber G A (lows H \ A) a).card = 0 →
        (fiber G A (H \ A) a).card ≤ 5) := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro p hp q hq hpq hAdj
    exact (mem_filter.mp hp).2.2 ⟨q, (mem_filter.mp hq).2.1.symm, hAdj.symm⟩
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLowSlots : (∀ a ∈ A, G.IsClique (fiber G A (lows H \ A) a : Set (Fin 67))) ∧
      (∀ a ∈ A, ∀ x ∈ fiber G A (lows H \ A) a, ∀ y ∈ fiber G A (H \ A) a,
        x ≠ y → G.Adj x y) :=
    thirteen_ten_seven_spoke_grade_eight_low_slots hG hNo14 hAlpha hLow hB hv hu hc hb huv
  obtain ⟨hLowClique, hMixed⟩ := hLowSlots
  have hEraseWidth (a : Fin 67) (ha : a ∈ A) : ((A.erase a) ∩ H).card ≤ 1 := by
    have hbc : bareContacts G H v = 1 := by
      have hsplit := bare_grade_spoke_split (G := G) (H := H) v
      omega
    have hAH : A ∩ H = {u} := by
      have hEq : A ∩ H = H.filter (Bare G v) := by
        ext y
        simp only [A, mem_inter, mem_filter, mem_univ, true_and]
        tauto
      rw [hEq]
      have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
      obtain ⟨w, hw⟩ := card_eq_one.mp hcard
      have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
      rw [hw] at huMem
      have huw : u = w := mem_singleton.mp huMem
      rw [hw, ← huw]
    have hsub : (A.erase a) ∩ H ⊆ A ∩ H := fun z hz =>
      mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have := card_le_card hsub
    rw [hAH] at this
    simpa using this
  have hvNotHighFiber (a : Fin 67) (ha : a ∈ A) : v ∉ fiber G A (H \ A) a := by
    intro h
    have hAll : A.filter (G.Adj v) = A :=
      filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2.1)
    have hpy := (mem_filter.mp h).2
    rw [hAll] at hpy
    have hcard1 : A.card = 1 := by rw [hpy, card_singleton]
    omega
  -- no independent triple of high privates at one anchor
  have hNoTriple (a : Fin 67) (ha : a ∈ A) {T : Finset (Fin 67)}
      (hTsub : T ⊆ fiber G A (H \ A) a) (hT3 : T.card = 3)
      (hTind : G.IsIndepSet T) : False := by
    have hvT : v ∉ T := fun h => hvNotHighFiber a ha (hTsub h)
    let J := A.erase a ∪ T
    have hJind : G.IsIndepSet J := by
      intro x hx y hy hxy hAdj
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hAind (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hAdj
      · exact (fiber_private (hTsub hy) (mem_sdiff.mp (mem_filter.mp (hTsub hy)).1).2).2.2
          x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hAdj.symm
      · exact (fiber_private (hTsub hx) (mem_sdiff.mp (mem_filter.mp (hTsub hx)).1).2).2.2
          y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hAdj
      · exact hTind hx hy hxy hAdj
    have hJ10 : J.card = 10 := by
      have hdis : Disjoint (A.erase a) T := Finset.disjoint_left.mpr fun z hz hzT =>
        (fiber_private (hTsub hzT) (mem_sdiff.mp (mem_filter.mp (hTsub hzT)).1).2).1
          (mem_of_mem_erase hz)
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hdis, card_erase_of_mem ha, hA8, hT3]
    have hvJ : v ∉ J := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hvA (mem_of_mem_erase h)
      · exact hvT h
    have hWidth : (J ∩ H).card ≤ 4 := by
      have hsub : J ∩ H ⊆ (A.erase a ∩ H) ∪ T := by
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_union.mp hzJ with hz | hz
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzH⟩)
        · exact mem_union_right _ hz
      have := card_le_card hsub
      have hunion := card_union_le (A.erase a ∩ H) T
      have herase := hEraseWidth a ha
      omega
    have hKeep : 6 ≤ bareContacts G J v := by
      have hsub : A.erase a ⊆ J.filter (Bare G v) := fun z hz =>
        mem_filter.mpr ⟨mem_union_left _ hz, (mem_filter.mp (mem_of_mem_erase hz)).2⟩
      have := card_le_card hsub
      rw [card_erase_of_mem ha, hA8] at this
      change 6 ≤ (J.filter (Bare G v)).card
      omega
    exact thirteen_ten_ten_impossible hG hNo14 hAlpha hLow hB hJind hJ10 hvJ hWidth hKeep
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    exact fiber_card_le_two hG (hLowClique a ha)
  · intro a ha hL2a
    by_contra hpos
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ :=
      one_lt_card.mp (by rw [hL2a]; norm_num : 1 < (fiber G A (lows H \ A) a).card)
    have hx1Low : x1 ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx1).1).1).2
    have hx2Low : x2 ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx2).1).1).2
    have hyHigh : y ∈ H := (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hx1neY : x1 ≠ y := fun h => hx1Low (h ▸ hyHigh)
    have hx2neY : x2 ≠ y := fun h => hx2Low (h ▸ hyHigh)
    have hadj12 : G.Adj x1 x2 := hLowClique a ha hx1 hx2 hx12
    have hadj1 : G.Adj x1 y := hMixed a ha x1 hx1 y hy hx1neY
    have hadj2 : G.Adj x2 y := hMixed a ha x2 hx2 y hy hx2neY
    exact four_clique_absurd hG
      ((fiber_private hx1 (mem_sdiff.mp (mem_filter.mp hx1).1).2).2.1).symm
      ((fiber_private hx2 (mem_sdiff.mp (mem_filter.mp hx2).1).2).2.1).symm hadj12
      (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2).2.1 hadj1.symm hadj2.symm
  · intro a ha hL1a
    by_contra! h3
    obtain ⟨T, hTsub, hT3⟩ :=
      exists_subset_card_eq (show 3 ≤ (fiber G A (H \ A) a).card from h3)
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hL1a]; norm_num : 0 < (fiber G A (lows H \ A) a).card)
    have hxLow : x ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
    by_cases hpair : ∃ y1 ∈ T, ∃ y2 ∈ T, y1 ≠ y2 ∧ G.Adj y1 y2
    · obtain ⟨y1, hy1, y2, hy2, hy12, hadj⟩ := hpair
      have hy1High : y1 ∈ H := (mem_sdiff.mp (mem_filter.mp (hTsub hy1)).1).1
      have hy2High : y2 ∈ H := (mem_sdiff.mp (mem_filter.mp (hTsub hy2)).1).1
      have hxNe1 : x ≠ y1 := fun h => hxLow (h ▸ hy1High)
      have hxNe2 : x ≠ y2 := fun h => hxLow (h ▸ hy2High)
      have hadj1 : G.Adj x y1 := hMixed a ha x hx y1 (hTsub hy1) hxNe1
      have hadj2 : G.Adj x y2 := hMixed a ha x hx y2 (hTsub hy2) hxNe2
      exact four_clique_absurd hG
        ((fiber_private (hTsub hy1) (mem_sdiff.mp (mem_filter.mp (hTsub hy1)).1).2).2.1).symm
        ((fiber_private (hTsub hy2) (mem_sdiff.mp (mem_filter.mp (hTsub hy2)).1).2).2.1).symm
        hadj (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2).2.1 hadj1 hadj2
    · have hTind : G.IsIndepSet T := by
        intro y1 hy1 y2 hy2 hy12 hadj
        exact hpair ⟨y1, hy1, y2, hy2, hy12, hadj⟩
      exact hNoTriple a ha hTsub hT3 hTind
  · intro a ha hL0a
    by_contra! h6
    obtain ⟨T, hTsub, hT6⟩ :=
      exists_subset_card_eq (show 6 ≤ (fiber G A (H \ A) a).card from h6)
    by_cases htri : ∃ y1 ∈ T, ∃ y2 ∈ T, ∃ y3 ∈ T,
        y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 ∧
          G.Adj y1 y2 ∧ G.Adj y1 y3 ∧ G.Adj y2 y3
    · obtain ⟨y1, hy1, y2, hy2, y3, hy3, hy12, hy13, hy23, ha12, ha13, ha23⟩ := htri
      have hN : G.IsNClique 3 ({y1, y2, y3} : Finset (Fin 67)) :=
        is3Clique_iff.mpr ⟨y1, y2, y3, ha12, ha13, ha23, rfl⟩
      refine hG _ (hN.insert (a := a) ?_)
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ((fiber_private (hTsub hy1) (mem_sdiff.mp (mem_filter.mp (hTsub hy1)).1).2).2.1).symm
      rcases mem_insert.mp hz with rfl | hz
      · exact ((fiber_private (hTsub hy2) (mem_sdiff.mp (mem_filter.mp (hTsub hy2)).1).2).2.1).symm
      · rw [mem_singleton.mp hz]
        exact ((fiber_private (hTsub hy3) (mem_sdiff.mp (mem_filter.mp (hTsub hy3)).1).2).2.1).symm
    · have hTriFree : G.CliqueFreeOn (T : Set (Fin 67)) 3 := by
        intro S hST hN
        obtain ⟨y1, y2, y3, ha12, ha13, ha23, hEq⟩ := is3Clique_iff.mp hN
        have hy1T : y1 ∈ T := hST (by rw [hEq]; exact mem_insert_self _ _)
        have hy2T : y2 ∈ T := hST (by rw [hEq]; exact mem_insert_of_mem (mem_insert_self _ _))
        have hy3T : y3 ∈ T := hST (by rw [hEq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        exact htri ⟨y1, hy1T, y2, hy2T, y3, hy3T, ha12.ne, ha13.ne, ha23.ne, ha12, ha13, ha23⟩
      have hind2 : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2 := by
        intro S hST hS
        by_contra! h3
        obtain ⟨R, hRS, hR3⟩ := exists_subset_card_eq h3
        have hRind : G.IsIndepSet R := hS.mono (fun z hz => hRS hz)
        exact hNoTriple a ha (fun z hz => hTsub (hST (hRS hz))) hR3 hRind
      have hSmall := Erdos151.Order67.triangleFree_independentTwo_card_le_five
        (G := G) hTriFree hind2
      omega

#print axioms thirteen_ten_seven_spoke_grade_eight_high_slots

end

end Erdos151.Order67.ElevenHighThirteen
