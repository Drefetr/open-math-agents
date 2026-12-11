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
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_deficient_mate_successor_special_grade_eight_round4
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
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (huDegree : 11 ≤ G.degree u)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ t ∈ H, Bare G y t ∧ bareDegree G t ≤ 8 ∧ PureAt G y ∧
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ q ∈ H,
      x ≠ v ∧ q ≠ v ∧ OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a q ∧ x ≠ q ∧ ¬ G.Adj x q ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G q ∧
      ((x = w ∨ x = z ∨ x = u) ∨ (q = w ∨ q = z ∨ q = u)) ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧ y ∉ J ∧ v ∉ J ∧
      bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4 ∧
      (J ∩ H).card = 6 ∧ 69 ≤ (∑ p ∈ J, bareDegree G p) ∧
      (∑ p ∈ J, bareDegree G p) ≤ 70 ∧ bareContacts G J v ≤ 2 ∧
      ∃ s, (s = w ∨ s = z ∨ s = u) ∧ s ∈ J ∧ bareDegree G s = 8 ∧
        (s = u → spokes G H s ≤ 5) ∧
        (s = w ∨ s = z → spokes G H s = 7 ∧ PureAt G s) := by
  obtain ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hSpecial,hLow19,
      hJind,hJ10,hJlocal,hyJ,hvJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound⟩ :=
    thirteen_ten_delta_five_deficient_mate_successor_mark_or_mate_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY hHighSum hHighLower
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzCap := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hGrade hzH hz7
  have huOuter := (mem_erase.mp hu).2
  have huH := (mem_sdiff.mp (mem_erase.mp huOuter).2).1
  have hCap (s : Fin 67) (hs : s = w ∨ s = z ∨ s = u) : bareDegree G s ≤ 8 := by
    rcases hs with rfl | rfl | rfl
    · omega
    · exact hzCap
    · exact huGrade
  have hMarkedPure (s : Fin 67) (hs : s = w ∨ s = z) (hs8 : bareDegree G s = 8) :
      spokes G H s = 7 ∧ PureAt G s := by
    rcases hs with rfl | rfl
    · exact ⟨hw7,thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hGrade
        (mem_inter.mp hw).2 hw7 hw8⟩
    · exact ⟨hz7,thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hGrade hzH hz7 hs8⟩
  have hMateSpokes (s : Fin 67) (hsu : s = u) (hs8 : bareDegree G s = 8) : spokes G H s ≤ 5 := by
    subst s
    have huw : Bare G u w := ⟨hwu.1.symm,fun ⟨r,hru,hrw⟩ => hwu.2 ⟨r,hrw,hru⟩⟩
    exact thirteen_ten_selected_mate_bare_eight_spokes_le_five_round4
      hG hNo14 hAlpha hLow hH hSpokes hGrade huH (mem_inter.mp hw).2 huDegree hs8 huw
  have hChosen : ∃ s, (s = w ∨ s = z ∨ s = u) ∧ s ∈ J ∧ bareDegree G s = 8 ∧
      (s = u → spokes G H s ≤ 5) ∧
      (s = w ∨ s = z → spokes G H s = 7 ∧ PureAt G s) := by
    rcases hSpecial with hxSpecial | hqSpecial
    · have hxCap := hCap x hxSpecial
      have hxEq : bareDegree G x = 8 := by omega
      exact ⟨x,hxSpecial,mem_insert_self _ _,hxEq,
        fun h => hMateSpokes x h hxEq,fun h => hMarkedPure x h hxEq⟩
    · have hqCap := hCap q hqSpecial
      have hqEq : bareDegree G q = 8 := by omega
      exact ⟨q,hqSpecial,mem_insert_of_mem (mem_insert_self _ _),hqEq,
        fun h => hMateSpokes q h hqEq,fun h => hMarkedPure q h hqEq⟩
  exact ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hSpecial,hLow19,
    hJind,hJ10,hJlocal,hyJ,hvJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound,hChosen⟩

#print axioms thirteen_ten_delta_five_deficient_mate_successor_special_grade_eight_round4
end
end Erdos151.Order67.ElevenHighThirteen