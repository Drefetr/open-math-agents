import Order67ThirteenHighTenMAtMostTwoRows
import Order67ThirteenHighTenSevenGradeEightMateDegree

/-! Exact selected-mark rows and the unique mate of the selected grade-eight
mark in the two-mark successor. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_selected_mark_omission_and_mate
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hvb : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∃ z ∈ (H.filter (fun x => spokes G H x = 7)) \ K,
        bareContacts G (K ∩ H) z = 0) ∧
      (∃ u ∈ H \ K, Bare G w u ∧ u ≠ v ∧
        u ∉ H.filter (fun x => spokes G H x = 7) ∧
        11 ≤ G.degree u ∧ bareDegree G u ≤ 8) := by
  let M := H.filter (fun x => spokes G H x = 7)
  let T := K ∩ H
  have hmle : M.card ≤ 2 := by simpa [M] using hm.le
  obtain ⟨w,hw,hw7,hwb,hOther,hOnly,hRest,hOmit,hShort,hCombined⟩ :=
    thirteen_ten_mle2_successor_selected_seven_profile
      hG hNo14 hAlpha hLow hB hH hSpokes hmle hK hK10 hv hvb hv6 hWidth hKeep hSum hSelected
  have hmRows := thirteen_ten_mle2_selected_seven_exact_rows
      hG hNo14 hAlpha hLow hB hH hSpokes hmle hK hK10 hv hvb hv6 hWidth hKeep hSum hSelected
  dsimp [M,T] at hmRows
  rcases hmRows with hImpossible | ⟨hm2,hDeltaLo,hDeltaHi,hOmit⟩
  · have hm2' : M.card = 2 := by simpa [M] using hm
    omega
  have hMcard : M.card = 2 := by simpa [M] using hm
  have hMissCard : (M \ K).card = 1 := by simpa [M] using hOmit
  obtain ⟨z,hzEq⟩ := card_eq_one.mp hMissCard
  have hzMiss : z ∈ M \ K := by rw [hzEq]; simp
  have hzM : z ∈ M := (mem_sdiff.mp hzMiss).1
  have hzOut : z ∉ K := (mem_sdiff.mp hzMiss).2
  have hZero : bareContacts G T z = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hp : 0 < (T.filter (Bare G z)).card := by simpa [bareContacts] using hpos
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hxT : x ∈ T := (mem_filter.mp hx).1
    have hzx : Bare G z x := (mem_filter.mp hx).2
    by_cases hxw : x = w
    · subst x
      exact thirteen_ten_two_seven_spoke_bare_adjacent_impossible
        hG hNo14 hAlpha hLow hB hH (mem_filter.mp hzM).1 (mem_inter.mp hw).2
        (mem_filter.mp hzM).2 hw7 hzx
    · have hxb := hOther x hxT hxw
      have hzH := (mem_filter.mp hzM).1
      have hz7 := (mem_filter.mp hzM).2
      have hz8 : bareDegree G z = 8 := by
        have hle := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hB hzH hz7
        have hpos' : 1 ≤ bareContacts G H z := by
          have hxH := (mem_inter.mp hxT).2
          have hp : 0 < (H.filter (Bare G z)).card :=
            card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,hzx⟩⟩
          simpa [bareContacts] using Nat.succ_le_of_lt hp
        have hsplit := bare_grade_spoke_split (G := G) (H := H) z
        have hn9 : bareDegree G z ≠ 9 := by
          intro hz9
          exact thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hB hzH hz7 hz9
        omega
      exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hxT).2 hz7 hz8 hzx hxb
  have hwContacts : bareContacts G H w = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) w
    rw [hwb,hw7] at hsplit
    omega
  have hposW : 0 < (H.filter (Bare G w)).card := by
    have hcard : (H.filter (Bare G w)).card = 1 := by simpa [bareContacts] using hwContacts
    omega
  let u := Classical.choose (card_pos.mp hposW)
  have huFilter : u ∈ H.filter (Bare G w) := Classical.choose_spec (card_pos.mp hposW)
  have huH : u ∈ H := (mem_filter.mp huFilter).1
  have hwu : Bare G w u := (mem_filter.mp huFilter).2
  have huK : u ∉ K := by
    intro huin
    have hne : w ≠ u := by
      intro he
      exact hwu.1.ne he
    exact hK (mem_inter.mp hw).1 huin hne hwu.1
  have huNotV : u ≠ v := by
    intro he
    have hwuV : Bare G w v := he ▸ hwu
    exact thirteen_ten_grade_eight_mate_impossible hG hNo14 hAlpha hLow hB hH
      (mem_inter.mp hw).2 (mem_sdiff.mp hv).1 hw7 hwb hwuV hvb
  have huNotM : u ∉ M := by
    intro huM
    exact thirteen_ten_two_seven_spoke_bare_adjacent_impossible
      hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 huH hw7 (mem_filter.mp huM).2 hwu
  have huNot9 : bareDegree G u ≠ 9 := by
    intro hu9
    exact thirteen_ten_grade_eight_mate_impossible hG hNo14 hAlpha hLow hB hH
      (mem_inter.mp hw).2 huH hw7 hwb hwu hu9
  have huGrade : bareDegree G u ≤ 8 := by
    have hub := hB u huH
    omega
  have huDegree : 11 ≤ G.degree u := thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven
    hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 huH hw7 hwb hwu
  exact ⟨w,hw,hw7,hwb,hOther,⟨z,hzMiss,hZero⟩,⟨u,mem_sdiff.mpr ⟨huH,huK⟩,
    hwu,huNotV,huNotM,huDegree,huGrade⟩⟩

#print axioms thirteen_ten_mle2_selected_mark_omission_and_mate

end

end Erdos151.Order67.ElevenHighThirteen
