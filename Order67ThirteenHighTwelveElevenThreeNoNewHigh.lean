import Order67ThirteenHighTwelveElevenThreeCrossingSaturation

/-! Excluding the no-new-high successor of an (11,3) bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A maximum successor of an (11,3) bare row must select a new high. -/
theorem rank_twelve_eleven_three_successor_selects_new_high
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    ¬ (J ∩ H ⊆ bareRow G u) := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hJ12 : J.card = 12 := by rw [hStep.size, hB11]
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes huH hu11 hu3 hJ hStep
  have hS8 : S.card = 8 := hSat.1
  have hSsubJ : S ⊆ J := hSat.2.1
  have hRet2 : bareContacts G (J \ H) u = 2 := hSat.2.2.1
  have hAllSeven := hSat.2.2.2
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  intro hNoNew
  have hHighEq : J ∩ H = S := by
    apply Subset.antisymm
    · intro x hx
      exact mem_inter.mpr ⟨hNoNew hx, (mem_inter.mp hx).2⟩
    · intro x hx
      exact mem_inter.mpr ⟨hSsubJ hx, (mem_inter.mp hx).2⟩
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal hJ12
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨huH, huJ⟩)
  change effective G J + bareContacts G (J \ H) u + spokeDeficit G H J +
    markedShortage G H J u ≤ 5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
  have hDef : spokeDeficit G H J = (J ∩ H).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ J ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hJ12, hH, hDef] at hBudget
  have hShort0 : markedShortage G H J u = 0 := by omega
  have hWout (w : Fin 67) (hw : w ∈ W) : w ∉ J := by
    intro hwJ
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
    exact hwB (hNoNew (mem_inter.mpr ⟨hwJ, hwH⟩))
  have hIn (w : Fin 67) (hw : w ∈ W) : 2 ≤ bareContacts G S w := by
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
    have hwu := ne_of_mem_erase hw
    have ht := single_le_sum (s := (H \ J).erase u)
      (f := fun x => 2 - bareContacts G (J ∩ H) x) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨hwH, hWout w hw⟩⟩)
    change 2 - bareContacts G (J ∩ H) w ≤ markedShortage G H J u at ht
    rw [hHighEq] at ht
    omega
  have hSeven (x : Fin 67) (hx : x ∈ S) : spokes G H x = 7 :=
    hAllSeven x (hHighEq.symm ▸ hx)
  have hOut (x : Fin 67) (hx : x ∈ S) : bareContacts G W x ≤ 1 := by
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    have hs7 := hSeven x hx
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
    have hHigh : bareContacts G H x ≤ 2 := by omega
    change (H.filter (Bare G x)).card ≤ 2 at hHigh
    have huContact : u ∈ H.filter (Bare G x) := mem_filter.mpr ⟨huH, hxu⟩
    have hSub : W.filter (Bare G x) ⊆ (H.filter (Bare G x)).erase u := by
      intro y hy
      have hyW := (mem_filter.mp hy).1
      have hyH := (mem_sdiff.mp (mem_of_mem_erase hyW)).1
      exact mem_erase.mpr ⟨ne_of_mem_erase hyW, mem_filter.mpr ⟨hyH, (mem_filter.mp hy).2⟩⟩
    have hc := card_le_card hSub
    rw [card_erase_of_mem huContact] at hc
    change bareContacts G W x ≤ _ at hc
    omega
  obtain ⟨hOutEq, hInEq⟩ := rank_twelve_eight_four_bare_crossing_saturation hS8 hW4 hOut hIn
  have hSGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x = 9 := by
    have hxH := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hx7 := hSeven x hx
    obtain ⟨w, hw⟩ := card_pos.mp (by change 0 < bareContacts G W x; rw [hOutEq x hx]; omega)
    have hwW := (mem_filter.mp hw).1
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
    have hwu := ne_of_mem_erase hwW
    have hxw := (mem_filter.mp hw).2
    have hwx : Bare G w x := ⟨hxw.1.symm, fun ⟨z, hwz, hxz⟩ => hxw.2 ⟨z, hxz, hwz⟩⟩
    exact rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
      huH hwH hwu hxH hx7 hux hwx
  have hWGrade (w : Fin 67) (hw : w ∈ W) : bareDegree G w ≤ 9 := by
    have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
    have hwu := ne_of_mem_erase hw
    have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
    obtain ⟨x, hx⟩ := card_pos.mp (by change 0 < bareContacts G S w; rw [hInEq w hw]; omega)
    have hxS := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxS).2
    have hux := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hwx := (mem_filter.mp hx).2
    have hxw : Bare G x w := ⟨hwx.1.symm, fun ⟨z, hxz, hwz⟩ => hwx.2 ⟨z, hwz, hxz⟩⟩
    have hExt := rank_twelve_eleven_three_nine_seven_other_spoke_external_degree_le_one c hH hAlpha hSpokes
      huH hu11 hu3 hxH hux (hSGrade x hxS) (hSeven x hxS) hwH hxw hwu
    change bareContacts G W w ≤ 1 at hExt
    have hPart : bareContacts G H w = bareContacts G S w + bareContacts G W w := by
      unfold bareContacts
      have he : H.filter (Bare G w) = (S.filter (Bare G w)) ∪ (W.filter (Bare G w)) := by
        ext y
        simp only [mem_filter, mem_union, S, W, mem_inter, mem_erase, mem_sdiff]
        constructor
        · rintro ⟨hyH, hwy⟩
          by_cases hyB : y ∈ B
          · exact Or.inl ⟨⟨hyB, hyH⟩, hwy⟩
          · have hyu : y ≠ u := by
              intro he
              subst y
              exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwy.1.symm, fun ⟨z, huz, hwz⟩ => hwy.2 ⟨z, hwz, huz⟩⟩⟩)
            exact Or.inr ⟨⟨hyu, hyH, hyB⟩, hwy⟩
        · rintro (⟨⟨_, hyH⟩, hwy⟩ | ⟨⟨_, hyH, _⟩, hwy⟩) <;> exact ⟨hyH, hwy⟩
      rw [he, card_union_of_disjoint]
      apply Finset.disjoint_left.mpr
      intro y hyS hyW
      exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hyW).1)).2 (mem_inter.mp (mem_filter.mp hyS).1).1
    have hHigh : bareContacts G H w ≤ 3 := by rw [hInEq w hw] at hPart; omega
    have hCut := (bare_row_cut (G := G) (H := H) w).1
    have hCut2 := (bare_row_cut (G := G) (H := H) w).2
    change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
    change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
    have hs := hSpokes w hwH
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
    by_contra! hn
    by_cases hw11 : bareDegree G w = 11
    · have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hwH hw11
      omega
    · have hw10 : bareDegree G w = 10 := by omega
      have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hwH hw10
      omega
  obtain ⟨x, hxS⟩ := card_pos.mp (by omega : 0 < S.card)
  have hxH := (mem_inter.mp hxS).2
  have hux := (mem_filter.mp (mem_inter.mp hxS).1).2
  obtain ⟨T, hT3, _, hTsub, _, hGradeSum, _⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hxH hux (hSGrade x hxS) (hSeven x hxS)
  change T ⊆ W at hTsub
  have hEach : ∀ y ∈ T, bareDegree G y ≤ 9 := fun y hy => hWGrade y (hTsub hy)
  have hs := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hT3] at hs
  omega

#print axioms rank_twelve_eleven_three_successor_selects_new_high
end Erdos151.Order67
