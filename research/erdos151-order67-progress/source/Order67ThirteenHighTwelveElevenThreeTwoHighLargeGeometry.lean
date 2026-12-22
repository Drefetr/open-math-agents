import Order67ThirteenHighTwelveElevenThreeTwoHighLargeOmission

/-! Any large external high is attached to an old (9,7) probe. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_large_external_sees_old_nine_and_has_external_degree_one
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwGrade : 10 ≤ bareDegree G w) :
    (∃ z ∈ bareRow G u ∩ H, Bare G w z ∧ bareDegree G z = 9 ∧ spokes G H z = 7) ∧
      bareContacts G ((H \ bareRow G u).erase u) w ≤ 1 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hwu := ne_of_mem_erase hwW
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hOutsideCap : bareContacts G (H \ B) w ≤ 3 := by
    have hSub : (H \ B).filter (Bare G w) ⊆ W.erase w := by
      intro x hx
      have hxOut := (mem_filter.mp hx).1
      have hwx := (mem_filter.mp hx).2
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨a, hua, hwa⟩ => hwx.2 ⟨a, hwa, hua⟩⟩⟩)
      exact mem_erase.mpr ⟨Ne.symm hwx.1.ne, mem_erase.mpr ⟨hxu, hxOut⟩⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hwW, hW4] at hh
    change bareContacts G (H \ B) w ≤ 3 at hh
    exact hh
  have hGradeCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
  have hHigh4 : 4 ≤ bareContacts G H w := by
    have hCut := (bare_row_cut (G := G) (H := H) w).1
    have hCut2 := (bare_row_cut (G := G) (H := H) w).2
    change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
    change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
    by_cases he : bareDegree G w = 11
    · have hh := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH he
      omega
    · have he10 : bareDegree G w = 10 := by omega
      have hh := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH he10
      omega
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) w
  have hOld : 1 ≤ bareContacts G S w := by
    have he : H ∩ B = S := inter_comm H B
    rw [he] at hPart
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (by change 0 < bareContacts G S w; omega)
  have hzS := (mem_filter.mp hz).1
  have hwz := (mem_filter.mp hz).2
  have hzH := (mem_inter.mp hzS).2
  have huz := (mem_filter.mp (mem_inter.mp hzS).1).2
  have hzu : Bare G z u := ⟨huz.1.symm, fun ⟨a, hza, hua⟩ => huz.2 ⟨a, hua, hza⟩⟩
  have hzw : Bare G z w := ⟨hwz.1.symm, fun ⟨a, hza, hwa⟩ => hwz.2 ⟨a, hwa, hza⟩⟩
  have hSub : ({u,w} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨huH, hzu⟩
    · exact mem_filter.mpr ⟨hwH, hzw⟩
  have hTwo := card_le_card hSub
  simp [hwu.symm] at hTwo
  change 2 ≤ bareContacts G H z at hTwo
  have hz7 := hSat.2.2.2 z (mem_inter.mpr ⟨hSat.2.1 hzS, hzH⟩)
  have hNew := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < ((J ∩ H) \ bareRow G u).card)
  have hqJ := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqB := (mem_sdiff.mp hq).2
  have hz9cap := rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB hzH huz
  have hz9 : bareDegree G z = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hCut2 := (bare_row_cut (G := G) (H := H) z).2
    change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hCut
    change (bareRow G z ∩ H).card = bareContacts G H z at hCut2
    omega
  have hW1 := rank_twelve_eleven_three_nine_seven_other_spoke_external_degree_le_one c hH hAlpha hSpokes
    huH hu11 hu3 hzH huz hz9 hz7 hwH hzw hwu
  exact ⟨⟨z, hzS, hwz, hz9, hz7⟩, hW1⟩

#print axioms rank_twelve_eleven_three_large_external_sees_old_nine_and_has_external_degree_one
end Erdos151.Order67
