import Order67ThirteenHighTenSelectedMateDeltaFiveHighRowsZeroOldLowRound4
import Order67ThirteenHighTenSelectedMateGradeNineRowNoMarkRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowSelectedWidthSevenCrossingRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowCrossingNonbareWitnessRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootSwapContactsRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRaw73RemainingExcessRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveActualSaturatedColumnsRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootResidualThreeRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootSevenSuccessorRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveActualRowsGradeEightRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveMarkSuccessorExactRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveMarkSuccessorSaturatedRound4
import Order67ThirteenHighTenSelectedMateGradeNineSwapOneMarkRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeMarkSwapSaturationRound4
import Order67ThirteenHighTenSelectedMateDeltaFivePrivateMateNoHighRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMarkOrMateRound4
import Order67ThirteenHighTenSelectedMateSpokesFiveRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorSpecialHighRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSelectedFullSuccessorRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveTwoFullSuccessorRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorRootTwoRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeSuccessorFourFourRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeRow32PureRound4
/-! The actual two-high successor must use an old selected high or one of the two exceptional highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
set_option maxHeartbeats 1000000
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_two_low_selected_raw73_low_row_crossing_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hzLow2 : bareContacts G (K \ H) z = 2)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (huDegree : 11 ≤ G.degree u)
    (hm : (H.filter (fun r => spokes G H r = 7)).card = 2)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ q ∈ H,
    ∃ b ∈ ((bareRow G y).erase a) \ H,
      x ≠ v ∧ q ≠ v ∧ OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a q ∧ x ≠ q ∧ ¬ G.Adj x q ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
      y ∉ J ∧ v ∉ J ∧ u ∉ J ∧
      (J ∩ H).card = 6 ∧ (∑ t ∈ J, bareDegree G t) = 69 ∧
      bareContacts G J y = 8 ∧
      (∀ t, t ∉ J → t ≠ y → bareContacts G J t ≤ 2) ∧
      bareDegree G b = 5 ∧ Bare G v b ∧ OrdinaryPrivateAt G J b v ∧
      (∀ l ∈ K \ H, ¬ G.Adj b l) ∧
      let I := insert v (J.erase b)
      G.IsIndepSet I ∧ I.card = 10 ∧ OrdinaryLocal G I ∧
      (I ∩ H).card = 7 ∧ (∑ t ∈ I, bareDegree G t) = 73 ∧
      bareContacts G I y = 7 ∧
      (∀ t ∈ ((K ∩ H).erase w).erase y, bareContacts G I t = 3) ∧
      (∑ t ∈ (univ \ I) \ insert y (((K ∩ H).erase w).erase y),
        (bareContacts G I t - 2)) ≤ 2 ∧
      (z ∈ J → ∃ r ∈ (J \ K).erase z, ∃ l ∈ (K \ H).filter (Bare G z),
        G.Adj r l ∧ ¬ G.Adj v r ∧ ¬ G.Adj z r ∧ r ∈ I ∧
        ((Bare G r l ∧ 3 ≤ bareContacts G I l ∧
          (∑ t ∈ ((univ \ I) \ insert y (((K ∩ H).erase w).erase y)).erase l,
            (bareContacts G I t - 2)) ≤ 1) ∨
         (¬ Bare G r l ∧ ∃ c, G.Adj c r ∧ G.Adj c l ∧ ¬ G.Adj c v ∧
            ¬ G.Adj c z ∧ c ∉ K ∧ c ∉ I))) := by
  obtain ⟨ t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hMarked,hLow19,
      hJind,hJ10,hJlocal,hyJ,hvJ,huJ,hHigh4,hLow4,hJWidth,hRaw69,hRawEq,hEff,hVbound,
        hHighEq,hLows5,hPair,hOtherNoEx,hOne,hOmitted,s,hsMark,hsJ,hs8,hs7,hsPure⟩ :=
    thirteen_ten_delta_five_deficient_mate_mark_successor_exact_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade huDegree hm hy hy5 hNoVY hHighSum hHighLower
  let J := insert x (insert q ((bareRow G y).erase a))
  obtain ⟨ b,hb,hvb,hPriv⟩ := thirteen_ten_delta_five_root_private_low_successor_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY
      ha hxH hqH hxv hqv hx hq hPair hJlocal hvJ rfl
  have hbJ : b ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hb).1)
  have hb5 := hLows5 b hb
  have hNext := thirteen_ten_root_low_private_successor_shape_round4 hAlpha hJind hJ10 hJlocal
    hbJ (mem_sdiff.mp hb).2 (mem_sdiff.mp hv).1 hvb hPriv hJWidth hRawEq hb5 hv9
  have hy8 : bareContacts G J y = 8 := by
    change bareContacts G (J ∩ H) y = 4 at hHigh4
    change bareContacts G (J \ H) y = 4 at hLow4
    have hp := bareContacts_partition (G := G) (I := J) (H := H) y
    omega
  have hRootLow := (thirteen_ten_grade_nine_root_low_anchors_round4 hG hNo14 hAlpha hLow hGrade
    hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth).1
  have hBmiss : ∀ l ∈ K \ H, ¬ G.Adj b l := by
    intro l hl hbl
    exact hvb.2 ⟨ l,(hRootLow l hl).2.1.symm,hbl.symm⟩
  let S := ((K ∩ H).erase w).erase y
  let I := insert v (J.erase b)
  obtain ⟨ p,hpX,hp9,hpFull,hp6,hpPure,hpu,hSat⟩ :=
    thirteen_ten_delta_five_actual_three_columns_saturated_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY
        ha hxH hqH hxv hqv hx hq hPair hJind rfl hOtherNoEx
  have hS2 : ∀ t ∈ S, bareContacts G J t = 2 := by
    intro t ht; exact (hSat t ht).2.1
  have hS0 : ∀ t ∈ S, bareContacts G (J \ H) t = 0 := by
    intro t ht; exact (hSat t ht).2.2
  have hSv : ∀ t ∈ S, Bare G v t :=
    thirteen_ten_delta_five_root_sees_residual_three_round4 hG hNo14 hAlpha hLow hGrade hH hSpokes
      hK hK10 hv hv9 hv6 hWidth hKeep hKeep8 hw hw8 hw7 hOther hDelta hz hzContact hu hwu
      huContact huGrade huDegree hm hy hy5 hNoVY hHighSum hHighLower
  have hSH : S ⊆ H := by
    intro t ht; exact (mem_inter.mp (mem_erase.mp (mem_erase.mp ht).2).2).2
  have hyvne : y ≠ v := by intro he; subst y; exact (mem_sdiff.mp hv).2 (mem_inter.mp (mem_of_mem_erase hy)).1
  have hyv : ¬ G.Adj y v := fun h => hNoVY h.symm
  have hyb : Bare G y b := (mem_filter.mp (mem_of_mem_erase (mem_sdiff.mp hb).1)).2
  have hCt := thirteen_ten_root_swap_four_contacts_round4 hJind hbJ (mem_sdiff.mp hb).2 hvJ hyJ hyvne hyv hyb hy8
    hSH hS2 hS0 hSv
  change y ∉ I ∧ bareContacts G I y = 7 ∧ S ⊆ univ \ I ∧
    (∀ t ∈ S, bareContacts G I t = 3) at hCt
  have hyTw : y ∈ (K ∩ H).erase w := hy
  have hS3 : S.card = 3 := by
    change (((K ∩ H).erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw,hWidth]
  have hyS : y ∉ S := by simp [S]
  have hIind : G.IsIndepSet I := hNext.1
  have hI10 : I.card = 10 := hNext.2.1
  have hIloc : OrdinaryLocal G I := hNext.2.2.1
  have hIraw : (∑ t ∈ I, bareDegree G t) = 73 := hNext.2.2.2.2.1
  have hBudget := thirteen_ten_raw73_four_forced_excess_round4 (I := I) (S := S) (y := y) hG hNo14 hIind hI10 hIloc
    hIraw hS3 hCt.2.2.1 hCt.1 hyS (by omega)
    (by intro t ht; have hh := hCt.2.2.2 t ht; omega)
  have hAdded : z ∈ J → ∃ r ∈ (J \ K).erase z, ∃ l ∈ (K \ H).filter (Bare G z),
      G.Adj r l ∧ ¬ G.Adj v r ∧ ¬ G.Adj z r ∧ r ∈ I ∧
      ((Bare G r l ∧ 3 ≤ bareContacts G I l ∧
        (∑ t ∈ ((univ \ I) \ insert y S).erase l, (bareContacts G I t - 2)) ≤ 1) ∨
       (¬ Bare G r l ∧ ∃ c, G.Adj c r ∧ G.Adj c l ∧ ¬ G.Adj c v ∧
          ¬ G.Adj c z ∧ c ∉ K ∧ c ∉ I)) := by
    intro hzJ
    let B := (K \ H).filter (Bare G z)
    have hB2 : B.card = 2 := hzLow2
    have hBL : B ⊆ K \ H := filter_subset _ _
    have hZB : ∀ l ∈ B, Bare G z l := fun l hl => (mem_filter.mp hl).2
    have hVB : ∀ l ∈ B, Bare G v l := fun l hl => (hRootLow l (hBL hl)).2
    have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hzK := (mem_sdiff.mp hz).2
    obtain ⟨r,hr,l,hl,hrl,hvr,hzr,hrI,hBareCase⟩ :=
      thirteen_ten_two_low_selected_width_seven_crossing_round4 hAlpha hK hK10 hJind hJ10
        hBL hB2 hzH hzK hzJ (mem_sdiff.mp hv).1 hvJ hZB hVB hbJ (mem_sdiff.mp hb).2 hvb
        (mem_inter.mp (mem_of_mem_erase hy)).2 hSH hBudget.1
    refine ⟨r,hr,l,hl,hrl,hvr,hzr,hrI,?_⟩
    by_cases hBare : Bare G r l
    · have hh := hBareCase hBare
      exact Or.inl ⟨hBare,hh.1,hh.2⟩
    · have hh := thirteen_ten_two_low_crossing_nonbare_witness_round4 hK hIind
        (mem_sdiff.mp (hBL hl)).1 hrI (hVB l hl) (hZB l hl) hrl hBare
      exact Or.inr ⟨hBare,hh⟩
  exact ⟨ a,ha,x,hxH,q,hqH,b,hb,hxv,hqv,hx,hq,hxq,hMiss,hJind,hJ10,hJlocal,
    hyJ,hvJ,huJ,hJWidth,hRawEq,hy8,hOtherNoEx,hb5,hvb,hPriv,hBmiss,
    hNext.1,hNext.2.1,hNext.2.2.1,hNext.2.2.2.1,hNext.2.2.2.2.1,hCt.2.1,hCt.2.2.2,hBudget.1,hAdded⟩

#print axioms thirteen_ten_delta_five_two_low_selected_raw73_low_row_crossing_round4
end
end Erdos151.Order67.ElevenHighThirteen