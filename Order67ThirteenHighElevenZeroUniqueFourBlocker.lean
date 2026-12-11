import Order67ThirteenHighElevenZeroUniqueFourTerminal

/-! A saturated successor cannot coexist with the local D-triple at a spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_zero_unique_four_terminal_blocks_spoke
    {G : SimpleGraph (Fin 67)} {H S W U J : Finset (Fin 67)} {p s w : Fin 67}
    (hSplit : H = insert p S ∪ W) (hDisjSW : Disjoint S W)
    (hSrow : S = H.filter (Bare G p)) (hW5 : W.card = 5)
    (hp11 : bareDegree G p = 11)
    (hsJ : s ∈ J) (hUsub : U ⊆ W) (hwU : w ∈ U)
    (hU3 : U.card = 3) (hBareSU : ∀ x ∈ U, Bare G s x)
    (hJ : G.IsIndepSet J) (hJH : (J ∩ H).card = 6) (hwJ : w ∉ J)
    (hJgrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 10)
    (hAtP : bareContacts G (J ∩ H) p = 2) : False := by
  have hpH : p ∈ H := by
    rw [hSplit]
    exact mem_union_left _ (mem_insert_self p S)
  have hpJ : p ∉ J := by
    intro hpMem
    have hle := hJgrade p (mem_inter.mpr ⟨hpMem, hpH⟩)
    omega
  let T := J ∩ S
  let V := J ∩ W
  have hFilter : (J ∩ H).filter (Bare G p) = T := by
    ext x
    simp [T, hSrow]
    tauto
  have hTcard : T.card = 2 := by
    change ((J ∩ H).filter (Bare G p)).card = 2 at hAtP
    rw [hFilter] at hAtP
    exact hAtP
  have hQeq : J ∩ H = T ∪ V := by
    ext x
    simp [T, V, hSplit, hpJ]
    tauto
  have hDisjTV : Disjoint T V := by
    apply Finset.disjoint_left.mpr
    intro x hxT hxV
    exact (Finset.disjoint_left.mp hDisjSW) (mem_inter.mp hxT).2 (mem_inter.mp hxV).2
  have hQcard : (J ∩ H).card = T.card + V.card := by
    rw [hQeq, card_union_of_disjoint hDisjTV]
  have hVcard : V.card = 4 := by omega
  have hwW : w ∈ W := hUsub hwU
  have hVsub : V ⊆ W.erase w := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxW := (mem_inter.mp hx).2
    exact mem_erase.mpr ⟨fun heq => hwJ (heq ▸ hxJ), hxW⟩
  have hWerase : (W.erase w).card = 4 := by rw [card_erase_of_mem hwW, hW5]
  have hVeq : V = W.erase w := by
    apply Finset.eq_of_subset_of_card_le hVsub
    rw [hVcard, hWerase]
  have hUerasePos : 0 < (U.erase w).card := by
    rw [card_erase_of_mem hwU, hU3]
    decide
  obtain ⟨x, hx⟩ := card_pos.mp hUerasePos
  have hxU : x ∈ U := (mem_erase.mp hx).2
  have hxne : x ≠ w := (mem_erase.mp hx).1
  have hxV : x ∈ V := by
    rw [hVeq]
    exact mem_erase.mpr ⟨hxne, hUsub hxU⟩
  have hxJ : x ∈ J := (mem_inter.mp hxV).1
  have hBare := hBareSU x hxU
  exact (hJ hsJ hxJ hBare.1.ne) hBare.1

#print axioms rank_eleven_zero_unique_four_terminal_blocks_spoke

open Classical in
theorem rank_eleven_zero_unique_four_no_D_from_local_spoke
    {G : SimpleGraph (Fin 67)} {H S W U : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hSplit : H = insert p S ∪ W) (hpW : p ∉ W)
    (hDisjSW : Disjoint S W) (hSrow : S = H.filter (Bare G p))
    (hW5 : W.card = 5) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hsJ : s ∈ S) (hUsub : U ⊆ W) (hU3 : U.card = 3)
    (hBareSU : ∀ x ∈ U, Bare G s x)
    (hDcount : 2 ≤ (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card)
    (hColumn : (W.filter (fun x => 3 ≤ bareContacts G S x)).card ≤ 1) : False := by
  let D := U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  let B := W.filter (fun x => 3 ≤ bareContacts G S x)
  have hChoose : ∃ w ∈ D, bareContacts G S w ≤ 2 := by
    by_contra hNo
    have hSub : D ⊆ B := by
      intro w hw
      have hwU := (mem_filter.mp hw).1
      have hwW := hUsub hwU
      have hwlarge : 3 ≤ bareContacts G S w := by
        by_contra h
        apply hNo
        exact ⟨w, hw, by omega⟩
      exact mem_filter.mpr ⟨hwW, hwlarge⟩
    have hDle : D.card ≤ B.card := card_le_card hSub
    change (U.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)).card ≤
      (W.filter (fun x => 3 ≤ bareContacts G S x)).card at hDle
    omega
  obtain ⟨w, hwD, hwcontact⟩ := hChoose
  have hwU : w ∈ U := (mem_filter.mp hwD).1
  have hwW : w ∈ W := hUsub hwU
  have hwH : w ∈ H := by
    rw [hSplit]
    exact Finset.mem_union.mpr (Or.inr hwW)
  have hw10 : bareDegree G w = 10 := (mem_filter.mp hwD).2.1
  have hw6 : spokes G H w = 6 := (mem_filter.mp hwD).2.2
  have hNotBare : ¬ Bare G w p := by
    intro hwp
    have hpw : Bare G p w := ⟨hwp.1.symm, fun ⟨z, hzp, hzw⟩ => hwp.2 ⟨z, hzw, hzp⟩⟩
    have hwS : w ∈ S := by
      rw [hSrow]
      exact mem_filter.mpr ⟨hwH, hpw⟩
    exact (Finset.disjoint_left.mp hDisjSW) hwS hwW
  obtain ⟨J, hJ, hwJ, hJH, _, _, hTypes, hKeep, hCross⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotBare hwH hw10 hw6
  have hIsoEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hJgrade : ∀ x ∈ J ∩ H, bareDegree G x ≤ 10 := by
    intro x hx
    have hxU : x ∉ isolates G H := by rw [hIsoEmpty]; simp
    have hxType := hTypes x (mem_sdiff.mpr ⟨hx, hxU⟩)
    rcases hxType with ⟨hx9, _⟩ | ⟨hx10, _⟩ <;> omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hpH : p ∈ H := by
      rw [hSplit]
      exact Finset.mem_union.mpr (Or.inl (mem_insert_self p S))
    have hpType := hJgrade p (mem_inter.mpr ⟨hpJ, hpH⟩)
    omega
  have hpne : p ≠ w := by
    intro heq
    subst w
    exact hpW (hUsub hwU)
  have hpH : p ∈ H := by
    rw [hSplit]
    exact Finset.mem_union.mpr (Or.inl (mem_insert_self p S))
  have hpIso : p ∉ isolates G H := by rw [hIsoEmpty]; simp
  have hpCrossMem : p ∈ ((H \ isolates G H) \ J).erase w := by
    apply mem_erase.mpr
    exact ⟨hpne, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hpH, hpIso⟩, hpJ⟩⟩
  have hCrossP := hCross p hpCrossMem
  have hAtP : bareContacts G (J ∩ H) p = 2 := by
    simpa [hIsoEmpty] using hCrossP
  have hCenterS : s ∈ J := by
    have hsH : s ∈ H := by
      rw [hSrow] at hsJ
      exact (mem_filter.mp hsJ).1
    have hws := hBareSU w hwU
    have hsw : Bare G w s := ⟨hws.1.symm, fun ⟨z, hzw, hzs⟩ => hws.2 ⟨z, hzs, hzw⟩⟩
    exact hKeep (mem_filter.mpr ⟨hsH, hsw⟩)
  exact rank_eleven_zero_unique_four_terminal_blocks_spoke
    hSplit hDisjSW hSrow hW5 hp11 hCenterS hUsub hwU hU3 hBareSU
    hJ hJH hwJ hJgrade hAtP

#print axioms rank_eleven_zero_unique_four_no_D_from_local_spoke
end Erdos151.Order67
