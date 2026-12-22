import Order67ThirteenHighTenSelectedMateActualRowsRound4
/-! Saturated selected shortage forces the external mate to meet a second selected high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_six_mate_second_high_round4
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
      ∃ y ∈ K ∩ H, y ≠ w ∧ bareDegree G y = 9 ∧ spokes G H y ≤ 6 ∧ Bare G y u := by
  let T := K ∩ H
  let R := (H \ K).erase v
  obtain ⟨w,hw,hw7,hw8,hOther,hOmitted,u,hu,hwu,huv,huMark,huDegree,huGrade⟩ :=
    thirteen_ten_mle2_selected_mark_omission_and_mate hG hNo14 hAlpha hLow hGrade hH hSpokes
      hK hK10 hv hv9 hv6 hWidth hKeep hSum hSelected hm
  obtain ⟨z,hz,hzContact⟩ := hOmitted
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have hzv : z ≠ v := by intro he; subst z; omega
  have hzR : z ∈ R := mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨hzH,hzK⟩⟩
  have huR : u ∈ R := mem_erase.mpr ⟨huv,hu⟩
  have huz : u ≠ z := by
    intro he
    subst u
    exact huMark (mem_sdiff.mp hz).1
  have hSpokeEq : spokeDeficit G H K = (∑ x ∈ T, (7 - spokes G H x)) + 5 := by
    have hh := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
    rw [hWidth] at hh
    simpa [T,Nat.add_comm] using hh
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  rw [hSpokeEq,hDelta] at hCap
  have hShort : (∑ x ∈ R, (2 - bareContacts G T x)) ≤ 2 := by
    change markedShortage G H K v ≤ 2
    omega
  have hErase := sum_erase_add (s := R) (f := fun x => 2 - bareContacts G T x) hzR
  change bareContacts G T z = 0 at hzContact
  rw [hzContact] at hErase
  have huRz : u ∈ R.erase z := mem_erase.mpr ⟨huz,huR⟩
  have huShort := single_le_sum (s := R.erase z) (f := fun x => 2 - bareContacts G T x)
    (fun _ _ => Nat.zero_le _) huRz
  have huTwo : 2 ≤ bareContacts G T u := by omega
  have huw : Bare G u w := ⟨hwu.1.symm, fun ⟨a,hau,haw⟩ => hwu.2 ⟨a,haw,hau⟩⟩
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,huw⟩
  have hP2 : 2 ≤ P.card := huTwo
  have hPositive : 0 < (P.erase w).card := by rw [card_erase_of_mem hwP]; omega
  obtain ⟨y,hyP⟩ := card_pos.mp hPositive
  have hyw := (mem_erase.mp hyP).1
  have hyT := (mem_filter.mp (mem_of_mem_erase hyP)).1
  have huy := (mem_filter.mp (mem_of_mem_erase hyP)).2
  have hyu : Bare G y u := ⟨huy.1.symm, fun ⟨a,hay,hau⟩ => huy.2 ⟨a,hau,hay⟩⟩
  have hy9 := hOther y hyT hyw
  have hy6 : spokes G H y ≤ 6 := by
    have hh := hSpokes y (mem_inter.mp hyT).2
    have hn : spokes G H y ≠ 7 := by
      intro he
      exact thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hGrade (mem_inter.mp hyT).2 he hy9
    omega
  exact ⟨w,hw,hw7,hw8,hOther,z,hz,hzContact,u,hu,hwu,huv,huMark,huDegree,huGrade,y,hyT,hyw,hy9,hy6,hyu⟩
#print axioms thirteen_ten_selected_delta_six_mate_second_high_round4
end
end Erdos151.Order67.ElevenHighThirteen
