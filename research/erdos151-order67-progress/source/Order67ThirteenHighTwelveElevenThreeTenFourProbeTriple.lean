import Order67ThirteenHighTwelveElevenThreeTenFourProbeOmit

/-! Every old-high probe uses exactly the omitted external triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_omitted_triple_independent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hz : z ∈ bareRow G u ∩ H) :
    G.IsIndepSet (↑((((H \ bareRow G u).erase u) \ J) : Finset (Fin 67)) : Set (Fin 67)) ∧
      28 ≤ ∑ x ∈ (((H \ bareRow G u).erase u) \ J), bareDegree G x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let O := W \ J
  let N := (J ∩ H) \ B
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by
    have hr := hSat.2.2.1
    omega : 0 < bareContacts G (J \ H) u)
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hqN : q ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ, hqH⟩, hqB⟩
  have hN1 : N.card = 1 := by
    have hp := card_pos.mpr ⟨q, hqN⟩
    change N.card ≤ 1 at hNew
    omega
  have hWN : W ∩ J = N := by
    ext x
    simp only [W, N, mem_inter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hxH, hxB⟩, hxJ⟩
      exact ⟨⟨hxJ, hxH⟩, hxB⟩
    · rintro ⟨⟨hxJ, hxH⟩, hxB⟩
      exact ⟨⟨fun he => huJ (he ▸ hxJ), hxH, hxB⟩, hxJ⟩
  have hO3 : O.card = 3 := by
    have hc := card_sdiff_add_card_inter W J
    change O.card + (W ∩ J).card = W.card at hc
    rw [hWN, hN1, hW4] at hc
    omega
  have hOut (x : Fin 67) (hx : x ∈ S) : bareContacts G O x ≤ 1 := by
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    have hx7 := hSat.2.2.2 x (mem_inter.mpr ⟨hSat.2.1 hx, hxH⟩)
    have hxCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    have hx9 : bareDegree G x ≤ 9 := by
      by_contra! hn
      by_cases hx11 : bareDegree G x = 11
      · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
        omega
      · have hx10 : bareDegree G x = 10 := by omega
        have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
        omega
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
    have hHigh : (H.filter (Bare G x)).card ≤ 2 := by
      change bareContacts G H x ≤ 2
      omega
    have huContact : u ∈ H.filter (Bare G x) := mem_filter.mpr ⟨huH, hxu⟩
    have hSub : O.filter (Bare G x) ⊆ (H.filter (Bare G x)).erase u := by
      intro y hy
      have hyO := (mem_filter.mp hy).1
      have hyW := (mem_sdiff.mp hyO).1
      have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
      exact mem_erase.mpr ⟨ne_of_mem_erase hyW, mem_filter.mpr ⟨hyH, (mem_filter.mp hy).2⟩⟩
    have hc := card_le_card hSub
    rw [card_erase_of_mem huContact] at hc
    change (O.filter (Bare G x)).card ≤ 1
    omega
  have hIn (w : Fin 67) (hw : w ∈ O) : 1 ≤ bareContacts G S w := by
    have hwW := (mem_sdiff.mp hw).1
    have hwJ := (mem_sdiff.mp hw).2
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
    exact rank_twelve_eleven_three_one_new_high_omitted_external_sees_old_high c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hwH (ne_of_mem_erase hwW) hwB hwJ
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hwJ⟩
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hSelectedEq : J ∩ H = insert q S := by
    ext x
    simp only [mem_inter, mem_insert, S]
    constructor
    · rintro ⟨hxJ, hxH⟩
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hxH⟩
      · have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
        exact Or.inl ((card_le_one.mp hNew) x hxN q hqN)
    · rintro (rfl | ⟨hxB, hxH⟩)
      · exact ⟨hqJ, hqH⟩
      · exact ⟨hSat.2.1 (mem_inter.mpr ⟨hxB, hxH⟩), hxH⟩
  have hSelected : ∀ y ∈ O, 2 ≤ bareContacts G (insert q S) y := by
    intro y hy
    have hyW := (mem_sdiff.mp hy).1
    have hyJ := (mem_sdiff.mp hy).2
    have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
    have hh := rank_twelve_eleven_three_omitted_external_two_selected_contacts c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hyH (ne_of_mem_erase hyW) hyJ
    rw [hSelectedEq] at hh
    exact hh
  have hSub : H.filter (Bare G w) ⊆ (insert q S).filter (Bare G w) := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hwx := (mem_filter.mp hx).2
    have hxw : x ≠ w := Ne.symm hwx.1.ne
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
    have hxSel : x ∈ insert q S := by
      by_cases hxB : x ∈ B
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, hxH⟩)
      · by_cases hxJ : x ∈ J
        · have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
          exact by
            have he := (card_le_one.mp hNew) x hxN q hqN
            simp [he]
        · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
          have hm := rank_twelve_eleven_three_one_new_high_large_omission_misses_others c hH hAlpha hSpokes
            huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hxW hxJ hxw
          exact False.elim (hm hwx.1)
    exact mem_filter.mpr ⟨hxSel, hwx⟩
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
  change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
  have hSix : 6 ≤ bareContacts G (insert q S) w := by
    have hh := card_le_card hSub
    change bareContacts G H w ≤ bareContacts G (insert q S) w at hh
    omega
  have hqS : q ∉ S := fun h => hqB (mem_inter.mp h).1
  have hInsert : bareContacts G (insert q S) w ≤ bareContacts G S w + 1 := by
    unfold bareContacts
    by_cases hqw : Bare G w q
    · simp [filter_insert, hqw, hqS]
    · simp [filter_insert, hqw]
  have hw5 : 5 ≤ bareContacts G S w := by omega
  have hw6 : ¬ Bare G w q → 6 ≤ bareContacts G S w := by
    intro hn
    have he : bareContacts G (insert q S) w = bareContacts G S w := by
      simp [bareContacts, filter_insert, hn]
    omega
  have hzProfile := rank_twelve_eleven_three_one_new_high_ten_four_old_highs_are_nine_seven c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hz
  have huz := (mem_filter.mp (mem_inter.mp hz).1).2
  obtain ⟨T, hT3, hTind, hTsub, hTcontains, hGrade, hDef⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hz).2 huz hzProfile.1 hzProfile.2
  change T ⊆ W at hTsub
  have hwT : w ∈ T := by
    by_contra hn
    have hh := sum_le_sum (s := T) (show ∀ x ∈ T, bareDegree G x ≤ 9 from by
      intro x hx
      have hxW := hTsub hx
      have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
      have hxu := ne_of_mem_erase hxW
      have hxw : x ≠ w := fun he => hn (he ▸ hx)
      exact rank_twelve_eleven_three_one_new_high_grade_le_nine_away_from_two c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hxH hxu hxw)
    rw [sum_const, smul_eq_mul, hT3] at hh
    omega
  have hqO : q ∉ O := fun h => (mem_sdiff.mp h).2 hqJ
  have hTsub2 : T ⊆ insert q O := by
    intro x hx
    have hxW := hTsub hx
    by_cases hxJ : x ∈ J
    · have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
      have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
      have hxN : x ∈ N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxB⟩
      have he := (card_le_one.mp hNew) x hxN q hqN
      simp [he]
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxW, hxJ⟩)
  have hqNotT := rank_twelve_eight_three_probe_omits_new_high hS8 hO3 hwO hqO hOut hIn hSelected hw6
    hT3 hTind hTsub2 hwT
  have hTO : T ⊆ O := by
    intro x hx
    rcases mem_insert.mp (hTsub2 hx) with he | he
    · exact False.elim (hqNotT (he ▸ hx))
    · exact he
  have heq : T = O := eq_of_subset_of_card_le hTO (by omega)
  subst T
  exact ⟨hTind, hGrade⟩

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_omitted_triple_independent
end Erdos151.Order67