import Order67ThirteenHighTenSelectedMateDeltaFiveTwoLowNineOldPairRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkTwoLowNineRowRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
import Order67ThirteenHighTenSelectedMateGradeNineRowNoMarkRound4
/-! Original rooted data supply the exact two-low nine-row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v w z : Fin 67}
open Classical in
theorem thirteen_ten_omitted_seven_mark_two_low_exact_reverse_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hWidth : (K ∩ H).card = 5)
    (hvH : v ∈ H) (hvK : v ∉ K) (hv9 : bareDegree G v = 9)
    (hKeep8 : 8 ≤ bareContacts G K v) (hKeepLow : 5 ≤ bareContacts G (K \ H) v)
    (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hzH : z ∈ H) (hzK : z ∉ K) (hzv : z ≠ v)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8) (hzPure : PureAt G z)
    (hzHigh0 : bareContacts G (K ∩ H) z = 0) (hzLow2 : bareContacts G (K \ H) z = 2) :
    ∃ B : Finset (Fin 67), B ⊆ K \ H ∧ B.card = 2 ∧
      (∀ t ∈ B, Bare G z t) ∧
      let I := insert z (K \ B)
      G.IsIndepSet I ∧ I.card = 9 ∧ (I ∩ H).card = 6 ∧ v ∉ I ∧
      bareContacts G I v = 6 ∧ (∑ t ∈ I, bareDegree G t) = 67 ∧
      ¬ OrdinaryLocal G I ∧ OrdinaryEnlargementStep G I K := by
  have hLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hRoot := thirteen_ten_grade_nine_successor_zero_other_excess_round4 hG hNo14 hLow hGrade hK hLocal hK10
    hvK hKeep8 (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hRaw : (∑ t ∈ K, bareDegree G t) = 69 := by
    have hh := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hh
    omega
  have hLowRoot := (thirteen_ten_grade_nine_root_low_anchors_round4 hG hNo14 hAlpha hLow hGrade
    hK hK10 hvK hKeep8 hKeepLow (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth).1
  have hvz : ¬ Bare G v z := by
    intro he
    have hzRow : z ∈ bareRow G v ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hzH⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH hvH hv9 z hzRow hz7
  obtain ⟨B,hBL,hB2,hBbare,hI,hI9,hI6,hvI,hV6,hIraw,hNext⟩ :=
    thirteen_ten_omitted_mark_two_low_nine_row_round4 hK hK10 hWidth hRaw hLowRoot
      hvK hRoot.2.1 hzH hzK hzv hvz hz8 hzPure hzHigh0 hzLow2
  have hBK : B ⊆ K := hBL.trans sdiff_subset
  have hReverse := thirteen_ten_two_low_nine_row_old_pair_round4 hK hK10 hBK hB2 hzK hBbare
  exact ⟨B,hBL,hB2,hBbare,hI,hI9,hI6,hvI,hV6,hIraw,hReverse.1,hReverse.2⟩
#print axioms thirteen_ten_omitted_seven_mark_two_low_exact_reverse_round4
end
end Erdos151.Order67.ElevenHighThirteen
