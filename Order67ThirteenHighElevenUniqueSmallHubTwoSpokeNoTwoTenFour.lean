import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeTenFourRow
/-! Two ten-four exterior highs cannot share the third high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_no_two_ten_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hyW : y ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqy : q ≠ y) (hqz : q ≠ z) (hyz : y ≠ z) (hNotAdj : ¬ G.Adj q y)
    (hq10 : bareDegree G q = 10) (hq4 : spokes G H q ≤ 4)
    (hy10 : bareDegree G y = 10) (hy4 : spokes G H y ≤ 4)
    (hqzBare : Bare G q z) (hyzBare : Bare G y z) : False := by
  let S := H.filter (Bare G p)
  let D := S.filter (fun x => spokes G H x ≠ 7)
  let A := bareRow G q
  have hqH := (mem_sdiff.mp hqW).1
  have hyH := (mem_sdiff.mp hyW).1
  have hzH := (mem_sdiff.mp hzW).1
  have hqp : q ≠ p := fun he => (mem_sdiff.mp hqW).2 (he ▸ mem_insert_self _ _)
  have hyp : y ≠ p := fun he => (mem_sdiff.mp hyW).2 (he ▸ mem_insert_self _ _)
  have hzS : z ∉ S := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
  obtain ⟨_,hD5,hQD,hQrow⟩ := rank_eleven_unique_small_hub_two_spoke_ten_four_exact_row
    c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hq10 hq4 hqzBare
  obtain ⟨_,_,hYD,hYrow⟩ := rank_eleven_unique_small_hub_two_spoke_ten_four_exact_row
    c hH hAlpha hpH hp11 hp2 hUnique hyW hqW hzW hqy.symm hyz hqz (fun h => hNotAdj h.symm) hy10 hy4 hyzBare
  change D.card = 5 at hD5
  change H.filter (Bare G q) = insert z D at hQrow
  change H.filter (Bare G y) = insert z D at hYrow
  have hz9 := rank_eleven_unique_small_hub_two_spoke_third_grade_le_nine
    c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hq10 (by omega) hqzBare
  have hDSp : ∀ x ∈ D, spokes G H x ≤ 6 := by
    intro x hxD
    have hxS := (mem_filter.mp hxD).1
    have hxH := (mem_filter.mp hxS).1
    have hpx := (mem_filter.mp hxS).2
    have hxQ : x ∈ H.filter (Bare G q) := hQrow.symm ▸ mem_insert_of_mem hxD
    have hxY : x ∈ H.filter (Bare G y) := hYrow.symm ▸ mem_insert_of_mem hxD
    have hqx := (mem_filter.mp hxQ).2
    have hyx := (mem_filter.mp hxY).2
    have h3 : 3 ≤ (H.filter (Bare G x)).card := by
      have hpq : p ≠ q := Ne.symm hqp
      have hpy : p ≠ y := Ne.symm hyp
      have hpair : ({p,q,y} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hpH,flipBare hpx⟩
        · exact mem_filter.mpr ⟨hqH,flipBare hqx⟩
        · exact mem_filter.mpr ⟨hyH,flipBare hyx⟩
      have hh := card_le_card hpair
      simp [hpq,hpy,hqy] at hh
      exact hh
    have hxp : x ≠ p := hpx.1.ne.symm
    have hb := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hxS
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
    omega
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card q).trans hq10
  have hAHigh : A ∩ H = insert z D := by
    have heq : A ∩ H = H.filter (Bare G q) := by ext x; simp [A,bareRow,and_comm]
    rw [heq,hQrow]
  have hzD : z ∉ D := fun h => hzS (mem_filter.mp h).1
  have hAH6 : (A ∩ H).card = 6 := by rw [hAHigh,card_insert_of_notMem hzD,hD5]
  have hAL4 : (A \ H).card = 4 := by have hh := card_sdiff_add_card_inter A H; omega
  have hDsubA : D ⊆ A := by
    intro x hx
    have hxQ : x ∈ H.filter (Bare G q) := hQrow.symm ▸ mem_insert_of_mem hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxQ).2⟩
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent q
  have hpA : p ∉ A := by
    intro h
    have hqpBare := (mem_filter.mp h).2
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare hqpBare⟩))
  have hqA : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hyA : y ∉ A := fun h => hNotAdj (mem_filter.mp h).2.1
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLoc hA10
    have hQC : bareContacts G A q = 10 := by
      have heq : A.filter (Bare G q) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G q)).card = 10
      rw [heq,hA10]
    have hPC : 5 ≤ bareContacts G A p := by
      have hh : D ⊆ A.filter (Bare G p) := by
        intro x hx
        exact mem_filter.mpr ⟨hDsubA hx,(mem_filter.mp (mem_filter.mp hx).1).2⟩
      have hc := card_le_card hh
      change D.card ≤ bareContacts G A p at hc
      omega
    have hYC : 6 ≤ bareContacts G A y := by
      have hh : insert z D ⊆ A.filter (Bare G y) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxD
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqzBare⟩,hyzBare⟩
        · have hyx : x ∈ H.filter (Bare G y) := hYrow.symm ▸ mem_insert_of_mem hxD
          exact mem_filter.mpr ⟨hDsubA hxD,(mem_filter.mp hyx).2⟩
      have hc := card_le_card hh
      rw [card_insert_of_notMem hzD,hD5] at hc
      change 6 ≤ bareContacts G A y at hc
      exact hc
    have hpq : p ≠ q := Ne.symm hqp
    have hpy : p ≠ y := Ne.symm hyp
    have hTriple : ({p,q,y} : Finset (Fin 67)) ⊆ univ \ A := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_univ _,hpA⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,hqA⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,hyA⟩
    have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
      hTriple (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hpq,hpy]),sum_insert (by simp [hqy]),sum_singleton] at hEx
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hHi : (∑ x ∈ A ∩ H, bareDegree G x) ≤ 9 * (A ∩ H).card := by
      have hh := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 9) (by
        intro x hx
        rw [hAHigh] at hx
        rcases mem_insert.mp hx with rfl | hxD
        · exact hz9
        · have hxS := (mem_filter.mp hxD).1
          have hxH := (mem_filter.mp hxS).1
          have hxp := (mem_filter.mp hxS).2.1.ne.symm
          have hb := hUnique x hxH hxp
          have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 (by omega) hUnique hxS
          omega)
      simpa [Nat.mul_comm] using hh
    have hLo : (∑ x ∈ A \ H, bareDegree G x) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := A \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSplit
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hRet := card_sdiff_add_card_inter A J
  have hSub : A ∩ J ⊆ J.filter (Bare G q) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hc := card_le_card hSub
  change _ ≤ bareContacts G J q at hc
  have hqJ : q ∉ J := by
    intro hqJ
    have hp : 0 < (J.filter (Bare G q)).card := by change 0 < bareContacts G J q; omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hb := (mem_filter.mp hx).2
    exact hJ hqJ (mem_filter.mp hx).1 hb.1.ne hb.1
  let LD := D \ J
  let LL := (A \ H) \ J
  have hLostUnion : LD ∪ LL ⊆ A \ J := by
    intro x hx
    rcases mem_union.mp hx with hxD | hxL
    · exact mem_sdiff.mpr ⟨hDsubA (mem_sdiff.mp hxD).1,(mem_sdiff.mp hxD).2⟩
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hxL).1).1,(mem_sdiff.mp hxL).2⟩
  have hLostDis : Disjoint LD LL := by
    apply Finset.disjoint_left.mpr
    intro x hxD hxL
    have hxDH := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hxD).1).1).1
    exact (mem_sdiff.mp (mem_sdiff.mp hxL).1).2 hxDH
  have hLostSum : LD.card + LL.card ≤ 1 := by
    have hh := card_le_card hLostUnion
    rw [card_union_of_disjoint hLostDis] at hh
    omega
  have hPartD := card_sdiff_add_card_inter D J
  have hPartL := card_sdiff_add_card_inter (A \ H) J
  change LD.card + (D ∩ J).card = D.card at hPartD
  change LL.card + ((A \ H) ∩ J).card = (A \ H).card at hPartL
  have hKeep8 : 8 ≤ (D ∩ J).card + ((A \ H) ∩ J).card := by omega
  have hLowSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G q) := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLowCard := card_le_card hLowSub
  change ((A \ H) ∩ J).card ≤ bareContacts G (J \ H) q at hLowCard
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ t ∈ H, ¬ G.Adj x t := by rw [hEmpty]; simp
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hqH,hqJ⟩)
  simp [hEmpty,hJ11] at hMark
  change effective G J + bareContacts G (J \ H) q + sevenDeficit G H J ≤ 81 at hMark
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hDefEach : ∀ x ∈ D ∩ J, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hh := hDSp x (mem_inter.mp hx).1
    omega
  have hDefD : (D ∩ J).card ≤ ∑ x ∈ D ∩ J, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := D ∩ J) (f := fun _ => (1 : ℕ)) hDefEach
    simpa using hh
  have hDsubH : D ⊆ H := fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hSubDef : D ∩ J ⊆ J ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2,hDsubH (mem_inter.mp hx).1⟩
  have hDefSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hSubDef (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ D ∩ J, (7 - spokes G H x)) ≤ sevenDeficit G H J at hDefSub
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_no_two_ten_four
end Erdos151.Order67
