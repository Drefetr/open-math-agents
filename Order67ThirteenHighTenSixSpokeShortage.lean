import Order67ThirteenHighTenNineSixSpokeHighSum44
import Order67ThirteenHighTenSevenSpokeOneSelected
import Order67ThirteenHighTenSevenGradeEightMateDegree
import Order67ThirteenHighTenSevenGradeEightDegree
import Order67ThirteenHighTenSevenGradeNineSpoke

/-! Graph-level shortage bound for the unique-selected branch of the `(9,6)`
successor.  The selected degree profile is exposed explicitly so this lemma can
be used independently of the sum-44 profile derivation. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A selected seven-spoke high in a sum-44 five-high profile is unique; it
has bare degree eight and the other four selected highs have bare degree nine. -/
theorem thirteen_ten_six_spoke_sum44_selected_profile
    {K : Finset (Fin 67)} (hWidth : (K ∩ H).card = 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∀ x ∈ K ∩ H, spokes G H x = 7 → x = w) := by
  classical
  obtain ⟨w, hw, hw7⟩ := hSelected
  let T := K ∩ H
  change 44 ≤ ∑ x ∈ T, bareDegree G x at hSum
  have hwT : w ∈ T := hw
  have hTcard : T.card = 5 := hWidth
  have hPoint : ∀ x ∈ T, bareDegree G x ≤ 9 := fun x hx => hB x (mem_inter.mp hx).2
  have hRestPoint : ∀ x ∈ T.erase w, bareDegree G x ≤ 9 := fun x hx =>
    hPoint x (mem_of_mem_erase hx)
  have hRestSumLe : (∑ x ∈ T.erase w, bareDegree G x) ≤ 36 := by
    calc
      (∑ x ∈ T.erase w, bareDegree G x) ≤ ∑ x ∈ T.erase w, 9 :=
        Finset.sum_le_sum (fun x hx => hRestPoint x hx)
      _ = 9 * (T.erase w).card := by simp [Nat.mul_comm]
      _ = 36 := by simp [card_erase_of_mem hwT, hTcard]
  have hwB8 : bareDegree G w = 8 := by
    have hsumSplit := Finset.sum_erase_add T (bareDegree G) hwT
    have hwBhi : 8 ≤ bareDegree G w := by
      rw [← hsumSplit] at hSum
      omega
    exact Nat.le_antisymm (hSevenB w hw hw7) hwBhi
  have hOther : ∀ x ∈ T, x ≠ w → bareDegree G x = 9 := by
    intro x hx hne
    have hxErase : x ∈ T.erase w := mem_erase.mpr ⟨hne, hx⟩
    have hsplit := Finset.sum_erase_add T (bareDegree G) hwT
    have hRestSum : 36 ≤ ∑ y ∈ T.erase w, bareDegree G y := by
      rw [← hsplit] at hSum
      omega
    have hterm : bareDegree G x = 9 := by
      by_contra hne9
      have hxb9 := hPoint x hx
      have hxb : bareDegree G x ≤ 8 := by omega
      have hsumUpper : (∑ y ∈ T.erase w, bareDegree G y) ≤ 35 := by
        have hsplitX := Finset.sum_erase_add (T.erase w) (bareDegree G) hxErase
        have hthird : (∑ y ∈ (T.erase w).erase x, bareDegree G y) ≤ 27 := by
          calc
            _ ≤ ∑ y ∈ (T.erase w).erase x, 9 :=
              Finset.sum_le_sum (fun y hy => hRestPoint y (mem_of_mem_erase hy))
            _ = 9 * ((T.erase w).erase x).card := by simp [Nat.mul_comm]
            _ = 27 := by simp [card_erase_of_mem hxErase, card_erase_of_mem hwT, hTcard]
        rw [← hsplitX]
        omega
      omega
    exact hterm
  have hOnly : ∀ x ∈ T, spokes G H x = 7 → x = w := by
    intro x hx hx7
    by_contra hne
    have := hOther x hx hne
    have hxsmall := hSevenB x hx hx7
    omega
  exact ⟨w, hw, hw7, hwB8, hOther, hOnly⟩

#print axioms thirteen_ten_six_spoke_sum44_selected_profile

open Classical in
/-- Every seven-spoke high other than the selected one contributes two units
of marked shortage in a `(9,6)` successor when the selected highs have the
sum-44 profile. -/
theorem thirteen_ten_six_spoke_unique_selected_shortage
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7) (hwb : bareDegree G w = 8)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) :
    2 * ((H.filter (fun x => spokes G H x = 7)).card - 1) ≤
      markedShortage G H K v := by
  let M := H.filter (fun x => spokes G H x = 7)
  let S := M.erase w
  have hv7 : v ∉ M := by
    intro hvM
    have := (mem_filter.mp hvM).2
    omega
  have hwM : w ∈ M := mem_filter.mpr ⟨(mem_inter.mp hw).2, hw7⟩
  have hSsubset : S ⊆ (H \ K).erase v := by
    intro z hz
    have hzM := mem_of_mem_erase hz
    have hzH : z ∈ H := (mem_filter.mp hzM).1
    have hz7 : spokes G H z = 7 := (mem_filter.mp hzM).2
    have hzw : z ≠ w := ne_of_mem_erase hz
    have hzK : z ∉ K := by
      intro hzKin
      have hzKH : z ∈ K ∩ H := mem_inter.mpr ⟨hzKin, hzH⟩
      have hzb := hOther z hzKH hzw
      exact thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hB hzH hz7 hzb
    have hzv : z ≠ v := by
      intro hEq
      subst z
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hZero : ∀ z ∈ S, bareContacts G (K ∩ H) z = 0 := by
    intro z hz
    have hzM := mem_of_mem_erase hz
    have hzH : z ∈ H := (mem_filter.mp hzM).1
    have hz7 : spokes G H z = 7 := (mem_filter.mp hzM).2
    have hzw : z ≠ w := ne_of_mem_erase hz
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hpos' : 0 < ((K ∩ H).filter (Bare G z)).card := by
      simpa [bareContacts] using hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos'
    have hxKH : x ∈ K ∩ H := (mem_filter.mp hx).1
    have hzx : Bare G z x := (mem_filter.mp hx).2
    by_cases hxw : x = w
    · subst x
      exact thirteen_ten_two_seven_spoke_bare_adjacent_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hw).2 hz7 hw7 hzx
    · have hxb := hOther x hxKH hxw
      have hzx' : Bare G z x := hzx
      have hContact : 1 ≤ bareContacts G H z := by
        have hsub : ({x} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
          intro y hy
          have : y = x := mem_singleton.mp hy
          subst y
          exact mem_filter.mpr ⟨(mem_inter.mp hxKH).2, hzx'⟩
        have := card_le_card hsub
        have hposCard : 0 < (H.filter (Bare G z)).card := by
          exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨(mem_inter.mp hxKH).2, hzx'⟩⟩
        have hOne : 1 ≤ (H.filter (Bare G z)).card := Nat.succ_le_of_lt hposCard
        simpa [bareContacts] using hOne
      have hsplit := bare_grade_spoke_split (G := G) (H := H) z
      have hzle := hB z hzH
      have hzb8 : bareDegree G z = 8 := by
        have hNot9 : bareDegree G z ≠ 9 := by
          intro h9
          exact thirteen_ten_seven_spoke_grade_nine_impossible
            hG hNo14 hAlpha hLow hB hzH hz7 h9
        omega
      exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hxKH).2 hz7 hzb8 hzx' hxb
  have hEach : ∀ z ∈ S, 2 - bareContacts G (K ∩ H) z = 2 := by
    intro z hz
    simp [hZero z hz]
  have hSumS : (∑ z ∈ S, (2 - bareContacts G (K ∩ H) z)) = 2 * S.card := by
    rw [Finset.sum_congr rfl hEach]
    simp [Nat.mul_comm]
  have hSubSum : (∑ z ∈ S, (2 - bareContacts G (K ∩ H) z)) ≤
      markedShortage G H K v := by
    unfold markedShortage
    exact Finset.sum_le_sum_of_subset_of_nonneg hSsubset (fun _ _ _ => Nat.zero_le _)
  have hCard : S.card = M.card - 1 := by
    simp [S, M, card_erase_of_mem hwM]
  have hBound : 2 * S.card ≤ markedShortage G H K v := by
    rw [← hSumS]
    exact hSubSum
  simpa [M, hCard] using hBound

#print axioms thirteen_ten_six_spoke_unique_selected_shortage

open Classical in
/-- The shortage bound and the one-selected deficit force at most three
seven-spoke highs in the `(9,6)` successor branch. -/
theorem thirteen_ten_six_spoke_unique_selected_count_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7) (hwb : bareDegree G w = 8)
    (hOnly : ∀ x ∈ K ∩ H, spokes G H x = 7 → x = w)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) :
    (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
  have hShort := thirteen_ten_six_spoke_unique_selected_shortage
    hG hNo14 hAlpha hLow hB hH hK hK10 hv hv6 hWidth hKeep hw hw7 hwb hOther
  have hDelta := thirteen_ten_one_selected_delta7_ge_four hSpokes hWidth hw hw7 hOnly
  exact thirteen_ten_seven_spoke_count_le_three_of_shortage
    hG hNo14 hAlpha hLow hB hH hK hK10 hv hWidth hKeep hDelta hShort

#print axioms thirteen_ten_six_spoke_unique_selected_count_le_three

open Classical in
/-- Complete selected branch from the sum-44 successor: derive its exact
selected-high profile, charge shortage, and conclude `m ≤ 3`. -/
theorem thirteen_ten_six_spoke_sum44_selected_count_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) :
    (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
  have hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8 := by
    intro x hx hx7
    exact thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB (mem_inter.mp hx).2 hx7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  exact thirteen_ten_six_spoke_unique_selected_count_le_three
    hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hw hw7 hwb hOnly hOther

#print axioms thirteen_ten_six_spoke_sum44_selected_count_le_three

open Classical in
/-- At `m=3`, the shortage and the seven-spoke deficit both hit their exact
caps: two omitted seven-spoke highs each spend two units, and the total
`δ₇` is four. -/
theorem thirteen_ten_six_spoke_sum44_m3_equality
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7)
    (hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∀ x ∈ K ∩ H, spokes G H x = 7 → x = w) ∧
      (∑ x ∈ K ∩ H, (7 - spokes G H x) = 4) ∧
      markedShortage G H K v = 4 := by
  have hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8 := by
    intro x hx hx7
    exact thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB (mem_inter.mp hx).2 hx7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  have hShort := thirteen_ten_six_spoke_unique_selected_shortage
    hG hNo14 hAlpha hLow hB hH hK hK10 hv hv6 hWidth hKeep hw hw7 hwb hOther
  have hShort4 : 4 ≤ markedShortage G H K v := by
    rw [hm3] at hShort
    omega
  have hCap := thirteen_ten_six_spoke_deficit_cap
    hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  have hDeltaEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  rw [hDeltaEq, hWidth] at hCap
  have hDeltaLo := thirteen_ten_one_selected_delta7_ge_four hSpokes hWidth hw hw7 hOnly
  have hDeltaEq4 : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 4 := by omega
  have hShortEq4 : markedShortage G H K v = 4 := by omega
  exact ⟨w, hw, hw7, hwb, hOther, hOnly, hDeltaEq4, hShortEq4⟩

#print axioms thirteen_ten_six_spoke_sum44_m3_equality

open Classical in
/-- Graph-level `(9,6)` successor bound, covering both the zero-selected and
the unique-selected seven-spoke cases. -/
theorem thirteen_ten_six_spoke_successor_seven_count_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v : Fin 67} (hv : v ∈ H) (hvb : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ v ∉ K ∧
      (K ∩ H).card = 5 ∧
      44 ≤ ∑ x ∈ K ∩ H, bareDegree G x ∧
      5 ≤ bareContacts G (K \ H) v ∧
      (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
  have hSpokes : ∀ x ∈ H, spokes G H x ≤ 7 :=
    fun x hx => ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hx
  obtain ⟨K, hK, hK10, hvK, hWidth, hSum, _hRetainHigh, hKeep⟩ :=
    thirteen_ten_six_spoke_successor_high_sum_ge_44
      hG hNo14 hAlpha hLow hB hv hvb hv6
  by_cases hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7
  · have hm := thirteen_ten_six_spoke_sum44_selected_count_le_three
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 (mem_sdiff.mpr ⟨hv, hvK⟩)
      hv6 hWidth hKeep hSum hSelected
    exact ⟨K, hK, hK10, hvK, hWidth, hSum, hKeep, hm⟩
  · have hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7 := by
      intro x hx hx7
      exact hSelected ⟨x, hx, hx7⟩
    have hm := thirteen_ten_seven_spoke_count_le_three
      hG hNo14 hAlpha hLow hB hH hK hK10 (mem_sdiff.mpr ⟨hv, hvK⟩) hv6 hWidth hKeep hNoSel
    exact ⟨K, hK, hK10, hvK, hWidth, hSum, hKeep, hm⟩

#print axioms thirteen_ten_six_spoke_successor_seven_count_le_three

end

end Erdos151.Order67.ElevenHighThirteen
