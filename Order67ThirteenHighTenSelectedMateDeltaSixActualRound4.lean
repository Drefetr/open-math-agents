import Order67ThirteenHighTenSelectedMateDeltaSixRangeRound4
import Order67ThirteenHighTenSelectedMateSpokePurityRound4
/-! Saturation produces an actual mate-neighbor that is pure unless it has four spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_six_actual_mate_neighbor_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 6) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      ∃ z ∈ (H.filter (fun x => spokes G H x = 7)) \ K,
        bareContacts G (K ∩ H) z = 0 ∧
      ∃ u ∈ H \ K, Bare G w u ∧ u ≠ v ∧
        u ∉ H.filter (fun x => spokes G H x = 7) ∧ 11 ≤ G.degree u ∧ bareDegree G u ≤ 8 ∧
      ∃ y ∈ K ∩ H, y ≠ w ∧ bareDegree G y = 9 ∧
        4 ≤ spokes G H y ∧ spokes G H y ≤ 6 ∧ Bare G y u ∧
        (spokes G H y = 4 ∨ PureAt G y) := by
  obtain ⟨w,hw,hw7,hw8,hOther,z,hz,hzContact,u,hu,hwu,huv,huMark,huDegree,huGrade,y,hy,hyw,hy9,_,hyu⟩ :=
    thirteen_ten_selected_delta_six_mate_second_high_round4 hG hNo14 hAlpha hLow hGrade hH hSpokes
      hK hK10 hv hv9 hv6 hWidth hKeep hSum hSelected hm hDelta
  obtain ⟨hyLo,hyHi⟩ := thirteen_ten_selected_delta_six_other_spokes_range_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta hy hyw
  have hPureOr : spokes G H y = 4 ∨ PureAt G y := by
    by_cases hy4 : spokes G H y = 4
    · exact Or.inl hy4
    · right
      by_cases hy5 : spokes G H y = 5
      · exact thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap hG hNo14 hAlpha hLow hGrade hH hSpokes
          (mem_inter.mp hy).2 hy9 hy5 (mem_sdiff.mp hu).1 hyu huGrade
      · have hy6 : spokes G H y = 6 := by omega
        exact thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade hy9 hy6
  exact ⟨w,hw,hw7,hw8,hOther,z,hz,hzContact,u,hu,hwu,huv,huMark,huDegree,huGrade,y,hy,hyw,hy9,hyLo,hyHi,hyu,hPureOr⟩
#print axioms thirteen_ten_selected_delta_six_actual_mate_neighbor_round4
end
end Erdos151.Order67.ElevenHighThirteen
