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
theorem thirteen_ten_delta_five_root_sees_residual_three_round4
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
    (hm : (H.filter (fun r => spokes G H r = 7)).card = 2)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∀ t ∈ ((K ∩ H).erase w).erase y, Bare G v t := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  let P := T.filter (Bare G v)
  have hyT := mem_of_mem_erase hy
  have hyw := (mem_erase.mp hy).1
  have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨ hyw,hyT⟩
  have hS3 : S.card = 3 := by
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
    change (K ∩ H).card - 1 - 1 = 3
    omega
  have hP3 : P.card = 3 := (thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth).2.1
  have hWmiss : ¬ Bare G v w := by
    intro hvw
    have hwRow : w ∈ bareRow G v ∩ H := mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _,hvw⟩,(mem_inter.mp hw).2⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH
      (mem_sdiff.mp hv).1 hv9 w hwRow hw7
  have hYmiss : ¬ Bare G v y := fun hvy => hNoVY hvy.1
  have hSub : P ⊆ S := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hvt := (mem_filter.mp ht).2
    have htw : t ≠ w := by intro he; subst t; exact hWmiss hvt
    have hty : t ≠ y := by intro he; subst t; exact hYmiss hvt
    exact mem_erase.mpr ⟨ hty,mem_erase.mpr ⟨ htw,htT⟩⟩
  have hEq : P = S := eq_of_subset_of_card_le hSub (by omega)
  intro t ht
  have htP : t ∈ P := hEq.symm ▸ ht
  exact (mem_filter.mp htP).2

#print axioms thirteen_ten_delta_five_root_sees_residual_three_round4
end
end Erdos151.Order67.ElevenHighThirteen