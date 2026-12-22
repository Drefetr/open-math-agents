import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkLowSupportRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootSwapExactContactRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
import Order67ThirteenHighTenSelectedMateGradeNineRowNoMarkRound4
/-! The unique-support swap retains exactly seven root contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v w z : Fin 67}
open Classical in
theorem thirteen_ten_omitted_seven_mark_exact_root_swap_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hWidth : (K ∩ H).card = 5)
    (hvH : v ∈ H) (hvK : v ∉ K) (hv9 : bareDegree G v = 9)
    (hKeep8 : 8 ≤ bareContacts G K v) (hKeepLow : 5 ≤ bareContacts G (K \ H) v)
    (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hzH : z ∈ H) (hzK : z ∉ K) (hzv : z ≠ v)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8) (hzPure : PureAt G z)
    (hzHigh0 : bareContacts G (K ∩ H) z = 0) :
    1 ≤ bareContacts G (K \ H) z ∧ bareContacts G (K \ H) z ≤ 2 ∧
    (bareContacts G (K \ H) z = 1 →
      ∃ b ∈ K \ H, Bare G z b ∧ OrdinaryPrivateAt G K b z ∧
        (∀ r, OrdinaryPrivateAt G K b r → r = z) ∧
        let J := insert z (K.erase b)
        G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
        (J ∩ H).card = 6 ∧ bareContacts G J v = 7 ∧
        (∑ t ∈ J, bareDegree G t) = 72) := by
  have hRoot := thirteen_ten_grade_nine_root_low_anchors_round4 hG hNo14 hAlpha hLow hGrade
    hK hK10 hvK hKeep8 hKeepLow (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hL5 : (K \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter K H
    omega
  have hLow5 : bareContacts G (K \ H) v = 5 := by
    have hh := card_le_card (filter_subset (Bare G v) (K \ H))
    change bareContacts G (K \ H) v ≤ (K \ H).card at hh
    omega
  have hK8 : bareContacts G K v = 8 := by
    have hh := bareContacts_partition (G := G) (I := K) (H := H) v
    omega
  have hvz : ¬ Bare G v z := by
    intro hvz
    have hzRow : z ∈ bareRow G v ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvz⟩,hzH⟩
    exact thirteen_ten_grade_nine_bare_row_no_seven_mark_round4 hG hNo14 hAlpha hLow hGrade hH hvH hv9 z hzRow hz7
  obtain ⟨hLo,hHi,hSwap⟩ := thirteen_ten_omitted_pure_mark_old_low_swap_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hWidth hvK hKeep8 hw hw8 hOther hzH hzK hzv hz8 hzPure hzHigh0
  refine ⟨hLo,hHi,?_⟩
  intro hOne
  obtain ⟨b,hb,hzb,hPriv,hUnique,hJ,hJ10,hJlocal,hJ6,hJroot,hJraw⟩ := hSwap hOne
  have hvb := (hRoot.1 b hb).2
  have hExact := thirteen_ten_swap_root_seven_exact_round4 (mem_sdiff.mp hb).1 hvb hzK hvz hK8
  exact ⟨b,hb,hzb,hPriv,hUnique,hJ,hJ10,hJlocal,hJ6,hExact,hJraw⟩
#print axioms thirteen_ten_omitted_seven_mark_exact_root_swap_round4
end
end Erdos151.Order67.ElevenHighThirteen
