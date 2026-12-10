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

private theorem bare_symm_local {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨x, hbx, hxa⟩ => h.2 ⟨x, hxa, hbx⟩⟩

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

open Classical in
/-- The equality case `m=3` with no selected seven-spoke high is impossible.
Sum-44 leaves at most one selected degree-eight high; its remaining degree
budget cannot cover the three omitted marks while meeting the retained cap. -/
theorem thirteen_ten_six_spoke_zero_selected_m3_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3) : False := by
  let M := H.filter (fun x => spokes G H x = 7)
  let T := K ∩ H
  change 44 ≤ ∑ x ∈ T, bareDegree G x at hSum
  have hMcard : M.card = 3 := by simpa [M] using hm3
  have hTcard : T.card = 5 := hWidth
  have hCap := thirteen_ten_six_spoke_deficit_cap
    hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  have hSpokeEq := thirteen_ten_spokeDeficit_eq_delta7 hSpokes (K := K)
  rw [hSpokeEq, hWidth] at hCap
  have hDelta := thirteen_ten_no_seven_spoke_delta7_ge_five hH hK hK10 hWidth hNoSel hSpokes
  have hMsub : M ⊆ (H \ K).erase v := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hz7 := (mem_filter.mp hz).2
    have hzK : z ∉ K := by
      intro hzK
      exact hNoSel z (mem_inter.mpr ⟨hzK, hzH⟩) hz7
    have hzv : z ≠ v := by
      intro heq
      subst z
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hEachBase : ∀ z ∈ M, 1 ≤ 2 - bareContacts G T z := by
    intro z hz
    exact thirteen_ten_omitted_seven_spoke_shortage hG hNo14 hAlpha hLow hB
      (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hSumShortLower : 3 ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
    have hsum := Finset.sum_le_sum (s := M) hEachBase
    calc
      3 ≤ M.card := by rw [hMcard]
      _ ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by simpa using hsum
  have hSumShortLe : (∑ z ∈ M, (2 - bareContacts G T z)) ≤ markedShortage G H K v := by
    unfold markedShortage
    exact Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => Nat.zero_le _)
  have hShort3 : 3 ≤ markedShortage G H K v := le_trans hSumShortLower hSumShortLe
  have hBudgetRaw :
      (∑ x ∈ K ∩ H, (7 - spokes G H x)) + markedShortage G H K v ≤ 8 := by
    omega
  have hBudget :
      (∑ x ∈ T, (7 - spokes G H x)) + markedShortage G H K v ≤ 8 := by
    simpa [T] using hBudgetRaw
  have hLowUnique : ∀ x ∈ T, bareDegree G x ≤ 8 →
      ∀ y ∈ T, y ≠ x → bareDegree G y = 9 := by
    intro x hx hxb y hy hyx
    have hsplitX := Finset.sum_erase_add T (bareDegree G) hx
    have hyErase : y ∈ T.erase x := mem_erase.mpr ⟨hyx, hy⟩
    have hsplitY := Finset.sum_erase_add (T.erase x) (bareDegree G) hyErase
    have hrest : (∑ z ∈ (T.erase x).erase y, bareDegree G z) ≤ 27 := by
      have hpoint : ∀ z ∈ (T.erase x).erase y, bareDegree G z ≤ 9 := by
        intro z hz
        exact hB z (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
      have hs := Finset.sum_le_sum (s := (T.erase x).erase y) hpoint
      have hcard : ((T.erase x).erase y).card = 3 := by
        simp [card_erase_of_mem hyErase, card_erase_of_mem hx, hTcard]
      simpa [Finset.sum_const, smul_eq_mul, hcard] using hs
    rw [← hsplitX, ← hsplitY] at hSum
    have hyb := hB y (mem_inter.mp hy).2
    have hyb9 : bareDegree G y = 9 := by
      by_contra hn
      have hyb8 : bareDegree G y ≤ 8 := by omega
      omega
    exact hyb9
  by_cases hLowSelected : ∃ x ∈ T, bareDegree G x ≤ 8
  · obtain ⟨x, hx, hxb⟩ := hLowSelected
    have hxb8 : bareDegree G x = 8 := by
      have hrest : (∑ y ∈ T.erase x, bareDegree G y) ≤ 36 := by
        have hp : ∀ y ∈ T.erase x, bareDegree G y ≤ 9 := fun y hy =>
          hB y (mem_inter.mp (mem_of_mem_erase hy)).2
        have hs := Finset.sum_le_sum (s := T.erase x) hp
        have hc : (T.erase x).card = 4 := by simp [card_erase_of_mem hx, hTcard]
        simpa [Finset.sum_const, smul_eq_mul, hc] using hs
      have hsplit := Finset.sum_erase_add T (bareDegree G) hx
      rw [← hsplit] at hSum
      omega
    have hOtherB : ∀ y ∈ T, y ≠ x → bareDegree G y = 9 := hLowUnique x hx (by omega)
    have hcCap := hSpokes x (mem_inter.mp hx).2
    have hcNo7 := hNoSel x hx
    have hcLe6 : spokes G H x ≤ 6 := by omega
    have hDeltaLower : 11 - spokes G H x ≤ ∑ y ∈ T, (7 - spokes G H y) := by
      have hxterm : 7 - spokes G H x ≤ ∑ y ∈ T, (7 - spokes G H y) :=
        Finset.single_le_sum (fun y hy => Nat.zero_le (7 - spokes G H y)) hx
      have hrestEach : ∀ y ∈ T.erase x, 1 ≤ 7 - spokes G H y := by
        intro y hy
        have hyT := mem_of_mem_erase hy
        have hyNo7 := hNoSel y hyT
        have hyCap := hSpokes y (mem_inter.mp hyT).2
        omega
      have hrest := Finset.sum_le_sum (s := T.erase x) hrestEach
      have hrestCard : 4 ≤ ∑ y ∈ T.erase x, (7 - spokes G H y) := by
        simpa [card_erase_of_mem hx, hTcard] using hrest
      have hsplit := Finset.sum_erase_add T (fun y => 7 - spokes G H y) hx
      rw [← hsplit]
      omega
    have hDeltaLow : (∑ y ∈ T, (7 - spokes G H y)) ≥ 5 := hDelta
    have hDegreeHigh : bareContacts G H x = 8 - spokes G H x := by
      have hsplit := bare_grade_spoke_split (G := G) (H := H) x
      rw [hxb8] at hsplit
      omega
    have hZeroB9 : ∀ z ∈ M, ∀ y ∈ T, y ≠ x → Bare G z y → False := by
      intro z hz y hy hyx hzy
      simp only [M, Finset.mem_filter] at hz
      have hzH := hz.1
      have hz7 := hz.2
      have hyb := hOtherB y hy hyx
      have hzContacts := thirteen_ten_seven_spoke_contacts_le_one hG hNo14 hAlpha hLow hB hzH hz7
      have hzPos : 1 ≤ bareContacts G H z := by
        have hsub : ({y} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
          intro a ha
          have hay : a = y := mem_singleton.mp ha
          subst a
          exact mem_filter.mpr ⟨(mem_inter.mp hy).2, hzy⟩
        have hpos := Finset.card_le_card hsub
        have hcard : 1 ≤ (H.filter (Bare G z)).card := by simpa using hpos
        simpa [bareContacts] using hcard
      have hzB8 : bareDegree G z = 8 := by
        have hzSplit := bare_grade_spoke_split (G := G) (H := H) z
        have hzB9Not : bareDegree G z ≠ 9 := by
          intro hz9
          exact thirteen_ten_seven_spoke_grade_nine_impossible
            hG hNo14 hAlpha hLow hB hzH hz7 hz9
        omega
      exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hy).2 hz7 hzB8 hzy hyb
    by_cases hcx : spokes G H x = 6
    · have hDegContacts : bareContacts G H x = 2 := by simpa [hDegreeHigh, hcx]
      have hNotAllContact : ∃ z ∈ M, ¬ Bare G x z := by
        by_contra hall
        have hsub : M ⊆ H.filter (Bare G x) := by
          intro z hz
          have hzH : z ∈ H := (mem_filter.mp hz).1
          exact mem_filter.mpr ⟨hzH, by
            by_contra hnot
            exact hall ⟨z, hz, hnot⟩⟩
        have hcard := Finset.card_le_card hsub
        have hCardContacts : (H.filter (Bare G x)).card = 2 := by
          simpa [bareContacts] using hDegContacts
        rw [hCardContacts, hMcard] at hcard
        omega
      obtain ⟨z0, hz0, hzx0⟩ := hNotAllContact
      have hZeroAtZ0 : bareContacts G T z0 = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hp
        have hp' : 0 < ((T.filter (Bare G z0)).card) := by simpa [bareContacts] using hp
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hp'
        have hyT := (mem_filter.mp hy).1
        have hzy := (mem_filter.mp hy).2
        by_cases hyx : y = x
        · subst y
          exact hzx0 (bare_symm_local hzy)
        · exact hZeroB9 z0 hz0 y hyT hyx hzy
      have hSumShortLower4 : 4 ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
        have hsplit := Finset.sum_erase_add M (fun z => 2 - bareContacts G T z) hz0
        have hrest : 2 ≤ ∑ z ∈ M.erase z0, (2 - bareContacts G T z) := by
          have heach : ∀ z ∈ M.erase z0, 1 ≤ 2 - bareContacts G T z := by
            intro z hz
            exact hEachBase z (mem_of_mem_erase hz)
          have hs := Finset.sum_le_sum (s := M.erase z0) heach
          have hc : (M.erase z0).card = 2 := by
            simp [card_erase_of_mem hz0, hMcard]
          simpa [hc] using hs
        rw [← hsplit]
        rw [hZeroAtZ0]
        omega
      have hShort4 : 4 ≤ markedShortage G H K v := le_trans hSumShortLower4 hSumShortLe
      omega
    · have hcLe5 : spokes G H x ≤ 5 := by omega
      have hDelta6 : 6 ≤ ∑ y ∈ T, (7 - spokes G H y) := by omega
      have hShort3' : 3 ≤ markedShortage G H K v := hShort3
      omega
  · have hAll9 : ∀ x ∈ T, bareDegree G x = 9 := by
      intro x hx
      have hb := hB x (mem_inter.mp hx).2
      have hnot : ¬ bareDegree G x ≤ 8 := by
        intro hle
        exact hLowSelected ⟨x, hx, hle⟩
      omega
    have hZeroAll : ∀ z ∈ M, bareContacts G T z = 0 := by
      intro z hz
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hp' : 0 < ((T.filter (Bare G z)).card) := by simpa [bareContacts] using hp
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hp'
      have hyT := (mem_filter.mp hy).1
      have hzy := (mem_filter.mp hy).2
      simp only [M, Finset.mem_filter] at hz
      have hzH := hz.1
      have hz7 := hz.2
      have hyb := hAll9 y hyT
      have hzContacts := thirteen_ten_seven_spoke_contacts_le_one hG hNo14 hAlpha hLow hB hzH hz7
      have hzPos : 1 ≤ bareContacts G H z := by
        have hsub : ({y} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
          intro a ha
          have hay : a = y := mem_singleton.mp ha
          subst a
          exact mem_filter.mpr ⟨(mem_inter.mp hyT).2, hzy⟩
        have hpos := Finset.card_le_card hsub
        have hcard : 1 ≤ (H.filter (Bare G z)).card := by simpa using hpos
        simpa [bareContacts] using hcard
      have hzB8 : bareDegree G z = 8 := by
        have hzSplit := bare_grade_spoke_split (G := G) (H := H) z
        have hzB9Not : bareDegree G z ≠ 9 := by
          intro hz9
          exact thirteen_ten_seven_spoke_grade_nine_impossible
            hG hNo14 hAlpha hLow hB hzH hz7 hz9
        omega
      exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hyT).2 hz7 hzB8 hzy hyb
    have hAllShort : 6 ≤ ∑ z ∈ M, (2 - bareContacts G T z) := by
      have heach : ∀ z ∈ M, 2 - bareContacts G T z = 2 := by
        intro z hz
        simp [hZeroAll z hz]
      calc
        6 ≤ M.card * 2 := by rw [hMcard]
        _ = ∑ z ∈ M, (2 - bareContacts G T z) := by
          rw [Finset.sum_congr rfl heach]
          simp [Nat.mul_comm]
    have hShort6 : 6 ≤ markedShortage G H K v := le_trans hAllShort hSumShortLe
    omega

#print axioms thirteen_ten_six_spoke_zero_selected_m3_impossible

open Classical in
/-- Equality `δ₇=4` in a unique-selected width-five row forces every other
selected high to have exactly six spokes. -/
theorem thirteen_ten_one_selected_delta_eq_four_forces_six
    {K : Finset (Fin 67)} (hWidth : (K ∩ H).card = 5)
    {w : Fin 67} (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hOnly : ∀ x ∈ K ∩ H, spokes G H x = 7 → x = w)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 4) :
    ∀ x ∈ K ∩ H, x ≠ w → spokes G H x = 6 := by
  classical
  let T := K ∩ H
  let R := T.erase w
  have hRcard : R.card = 4 := by simp [R, T, card_erase_of_mem hw, hWidth]
  have hRsum : (∑ x ∈ R, (7 - spokes G H x)) = 4 := by
    rw [← Finset.sum_erase_add T (fun x => 7 - spokes G H x) hw] at hDelta
    simp [R, T, hw7] at hDelta
    exact hDelta
  intro x hx hxw
  have hxR : x ∈ R := mem_erase.mpr ⟨hxw, hx⟩
  have hxNot7 : spokes G H x ≠ 7 := by
    intro hx7
    exact hxw (hOnly x hx hx7)
  have hxCap := hSpokes x (mem_inter.mp hx).2
  have hxTermLo : 1 ≤ 7 - spokes G H x := by omega
  have hthird : 3 ≤ ∑ y ∈ R.erase x, (7 - spokes G H y) := by
    have heach : ∀ y ∈ R.erase x, 1 ≤ 7 - spokes G H y := by
      intro y hy
      have hyR := mem_of_mem_erase hy
      have hyT := mem_of_mem_erase hyR
      have hyNot7 : spokes G H y ≠ 7 := by
        intro hy7
        have hyw : y ≠ w := ne_of_mem_erase hyR
        exact hyw (hOnly y hyT hy7)
      have hyCap := hSpokes y (mem_inter.mp hyT).2
      omega
    have hs := Finset.sum_le_sum (s := R.erase x) heach
    have hc : (R.erase x).card = 3 := by simp [card_erase_of_mem hxR, hRcard]
    simpa [hc] using hs
  have hsplit := Finset.sum_erase_add R (fun y => 7 - spokes G H y) hxR
  have hxTermHi : 7 - spokes G H x ≤ 1 := by
    rw [← hsplit] at hRsum
    omega
  omega

#print axioms thirteen_ten_one_selected_delta_eq_four_forces_six

open Classical in
/-- When `m=3`, every high bare neighbor of a `(9,6)` high is again `(9,6)`.
The zero-selected branch is excluded first; the selected branch then has the
exact equality profile. -/
theorem thirteen_ten_m3_grade_nine_six_neighbors_closed
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3)
    {x y : Fin 67} (hx : x ∈ H) (hxb : bareDegree G x = 9)
    (hxc : spokes G H x = 6) (hy : y ∈ H) (hxy : Bare G x y) :
    bareDegree G y = 9 ∧ spokes G H y = 6 := by
  have hSpokes : ∀ z ∈ H, spokes G H z ≤ 7 :=
    fun z hz => ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hz
  obtain ⟨K, hK, hK10, hxK, hWidth, hSum, hKeepHigh, hKeep⟩ :=
    thirteen_ten_six_spoke_successor_high_sum_ge_44
      hG hNo14 hAlpha hLow hB hx hxb hxc
  have hSelected : ∃ z ∈ K ∩ H, spokes G H z = 7 := by
    by_contra h
    have hNoSel : ∀ z ∈ K ∩ H, spokes G H z ≠ 7 := by
      intro z hz hz7
      exact h ⟨z, hz, hz7⟩
    apply thirteen_ten_six_spoke_zero_selected_m3_impossible
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10
      (mem_sdiff.mpr ⟨hx, hxK⟩) hxc hWidth hKeep hSum hNoSel hm3
  have hSevenB : ∀ z ∈ K ∩ H, spokes G H z = 7 → bareDegree G z ≤ 8 := by
    intro z hz hz7
    exact thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB (mem_inter.mp hz).2 hz7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  have hEquality := thirteen_ten_six_spoke_sum44_m3_equality
    hG hNo14 hAlpha hLow hB hH hSpokes hK hK10
    (mem_sdiff.mpr ⟨hx, hxK⟩) hxc hWidth hKeep hSum hSelected hm3
  rcases hEquality with ⟨w', hw', hw'7, hw'b, hOther', hOnly', hDelta4, hShort4⟩
  have hww' : w = w' := by
    have := hOnly' w hw hw7
    exact this
  subst w'
  have hyK : y ∈ K ∩ H := by
    have hyKeep : y ∈ K := hKeepHigh (mem_filter.mpr ⟨hy, hxy⟩)
    exact mem_inter.mpr ⟨hyKeep, hy⟩
  have hyne : y ≠ w := by
    intro heq
    subst y
    have hwx : Bare G w x := bare_symm_local hxy
    exact thirteen_ten_grade_eight_mate_impossible
      hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 hx hw7 hwb hwx hxb
  have hyb := hOther y hyK hyne
  have hyc := thirteen_ten_one_selected_delta_eq_four_forces_six
    hWidth hw hw7 hSpokes hOnly hDelta4 y hyK hyne
  exact ⟨hyb, hyc⟩

#print axioms thirteen_ten_m3_grade_nine_six_neighbors_closed

open Classical in
/-- The two omitted seven-spoke highs saturate all four shortage units at
`m=3`; every other omitted high therefore has two selected-high contacts. -/
theorem thirteen_ten_m3_other_omitted_shortage_zero
    {K : Finset (Fin 67)} {v w u : Fin 67}
    (hWidth : (K ∩ H).card = 5) (hv6 : spokes G H v = 6)
    (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7)
    (hOnly : ∀ x ∈ K ∩ H, spokes G H x = 7 → x = w)
    (hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3)
    (hMsub : (H.filter (fun x => spokes G H x = 7)).erase w ⊆ (H \ K).erase v)
    (hZero : ∀ z ∈ (H.filter (fun x => spokes G H x = 7)).erase w,
      bareContacts G (K ∩ H) z = 0)
    (huD : u ∈ (H \ K).erase v)
    (huNotM : u ∉ H.filter (fun x => spokes G H x = 7))
    (hShort : markedShortage G H K v = 4) :
    2 ≤ bareContacts G (K ∩ H) u := by
  let M := H.filter (fun x => spokes G H x = 7)
  let S := M.erase w
  let D := (H \ K).erase v
  have hwM : w ∈ M := mem_filter.mpr ⟨(mem_inter.mp hw).2, hw7⟩
  have hMcard : M.card = 3 := by simpa [M] using hm3
  have hScard : S.card = 2 := by simp [S, M, card_erase_of_mem hwM, hMcard]
  have hSumS : (∑ z ∈ S, (2 - bareContacts G (K ∩ H) z)) = 4 := by
    have heach : ∀ z ∈ S, 2 - bareContacts G (K ∩ H) z = 2 := by
      intro z hz
      rw [hZero z hz]
    rw [Finset.sum_congr rfl heach]
    simp [hScard, Nat.mul_comm]
  have huNotS : u ∉ S := by
    intro huS
    exact huNotM (mem_of_mem_erase huS)
  by_contra huSmall
  have huContactLe : bareContacts G (K ∩ H) u ≤ 1 := by omega
  have huTerm : 1 ≤ 2 - bareContacts G (K ∩ H) u := by omega
  have hsumLower : 5 ≤ ∑ z ∈ insert u S, (2 - bareContacts G (K ∩ H) z) := by
    rw [Finset.sum_insert huNotS, hSumS]
    omega
  have hInsertSub : insert u S ⊆ D := by
    intro z hz
    rcases mem_insert.mp hz with hzu | hzS
    · subst z
      exact huD
    · exact hMsub hzS
  have hsumLe : (∑ z ∈ insert u S, (2 - bareContacts G (K ∩ H) z)) ≤
      markedShortage G H K v := by
    unfold markedShortage
    exact Finset.sum_le_sum_of_subset_of_nonneg hInsertSub (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms thirteen_ten_m3_other_omitted_shortage_zero

open Classical in
/-- The selected `m=3` equality is impossible: its seven-spoke high has an
omitted bare mate whose forced second contact would close a forbidden
`(9,6)` high-neighbor chain. -/
theorem thirteen_ten_six_spoke_selected_m3_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hvb : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeepHigh : H.filter (Bare G v) ⊆ K)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) : False := by
  have hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8 := by
    intro x hx hx7
    exact thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB (mem_inter.mp hx).2 hx7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  have hEquality := thirteen_ten_six_spoke_sum44_m3_equality
    hG hNo14 hAlpha hLow hB hH hSpokes hK hK10 hv hv6 hWidth hKeep hSum hSelected hm3
  rcases hEquality with ⟨w', hw', hw'7, hw'b, hOther', hOnly', hDelta4, hShort4⟩
  have hww' : w = w' := hOnly' w hw hw7
  subst w'
  have hC6 := thirteen_ten_one_selected_delta_eq_four_forces_six
    hWidth hw hw7 hSpokes hOnly hDelta4
  have hMsub : (H.filter (fun x => spokes G H x = 7)).erase w ⊆ (H \ K).erase v := by
    intro z hz
    have hzM := mem_of_mem_erase hz
    have hzH := (mem_filter.mp hzM).1
    have hz7 := (mem_filter.mp hzM).2
    have hzw : z ≠ w := ne_of_mem_erase hz
    have hzK : z ∉ K := by
      intro hzKin
      have hzKH : z ∈ K ∩ H := mem_inter.mpr ⟨hzKin, hzH⟩
      exact hzw (hOnly z hzKH hz7)
    have hzv : z ≠ v := by
      intro heq
      subst z
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hOmittedZero : ∀ z ∈ (H.filter (fun x => spokes G H x = 7)).erase w,
      bareContacts G (K ∩ H) z = 0 := by
    intro z hz
    have hzM := mem_of_mem_erase hz
    have hzH := (mem_filter.mp hzM).1
    have hz7 := (mem_filter.mp hzM).2
    have hzw := ne_of_mem_erase hz
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hpos' : 0 < ((K ∩ H).filter (Bare G z)).card := by simpa [bareContacts] using hpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
    have hyKH := (mem_filter.mp hy).1
    have hzy := (mem_filter.mp hy).2
    by_cases hyw : y = w
    · subst y
      exact thirteen_ten_two_seven_spoke_bare_adjacent_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hw).2 hz7 hw7 hzy
    · have hyb := hOther y hyKH hyw
      have hzContacts := thirteen_ten_seven_spoke_contacts_le_one hG hNo14 hAlpha hLow hB hzH hz7
      have hzPos : 1 ≤ bareContacts G H z := by
        have hsub : ({y} : Finset (Fin 67)) ⊆ H.filter (Bare G z) := by
          intro a ha
          have hay : a = y := mem_singleton.mp ha
          subst a
          exact mem_filter.mpr ⟨(mem_inter.mp hyKH).2, hzy⟩
        have hcard := Finset.card_le_card hsub
        have hone : 1 ≤ (H.filter (Bare G z)).card := by simpa using hcard
        simpa [bareContacts] using hone
      have hzB8 : bareDegree G z = 8 := by
        have hsplit := bare_grade_spoke_split (G := G) (H := H) z
        have hzB9Not : bareDegree G z ≠ 9 := by
          intro hz9
          exact thirteen_ten_seven_spoke_grade_nine_impossible
            hG hNo14 hAlpha hLow hB hzH hz7 hz9
        omega
      exact thirteen_ten_grade_eight_mate_impossible
        hG hNo14 hAlpha hLow hB hH hzH (mem_inter.mp hyKH).2 hz7 hzB8 hzy hyb
  have huExists : ∃ u, u ∈ H ∧ Bare G w u := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) w
    have hContacts : bareContacts G H w = 1 := by rw [hwb, hw7] at hsplit; omega
    have hcard : (H.filter (Bare G w)).card = 1 := by simpa [bareContacts] using hContacts
    have hpos : 0 < (H.filter (Bare G w)).card := by omega
    have hne : (H.filter (Bare G w)).Nonempty := Finset.card_pos.mp hpos
    rcases hne with ⟨u, hu⟩
    exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
  obtain ⟨u, huH, hwu⟩ := huExists
  have huK : u ∉ K := by
    intro huKin
    exact hK (mem_inter.mp hw).1 huKin hwu.1.ne hwu.1
  have huNotV : u ≠ v := by
    intro heq
    subst u
    exact thirteen_ten_grade_eight_mate_impossible
      hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 (mem_sdiff.mp hv).1 hw7 hwb hwu hvb
  have huNotSeven : spokes G H u ≠ 7 := by
    intro hu7
    exact thirteen_ten_two_seven_spoke_bare_adjacent_impossible
      hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 huH hw7 hu7 hwu
  have huNotNine : bareDegree G u ≠ 9 := by
    intro hu9
    exact thirteen_ten_grade_eight_mate_impossible
      hG hNo14 hAlpha hLow hB hH (mem_inter.mp hw).2 huH hw7 hwb hwu hu9
  have huD : u ∈ (H \ K).erase v := mem_erase.mpr ⟨huNotV, mem_sdiff.mpr ⟨huH, huK⟩⟩
  have huNotM : u ∉ H.filter (fun x => spokes G H x = 7) := by
    intro huM
    exact huNotSeven (mem_filter.mp huM).2
  have huContacts := thirteen_ten_m3_other_omitted_shortage_zero
    hWidth hv6 hw hw7 hOnly hm3 hMsub hOmittedZero huD huNotM hShort4
  have hContactSetCard : ((K ∩ H).filter (Bare G u)).card ≥ 2 := by
    simpa [bareContacts] using huContacts
  have hwInContact : w ∈ (K ∩ H).filter (Bare G u) :=
    mem_filter.mpr ⟨hw, bare_symm_local hwu⟩
  have hSecond : ∃ x ∈ (K ∩ H).filter (Bare G u), x ≠ w := by
    by_contra hall
    have hsub : (K ∩ H).filter (Bare G u) ⊆ {w} := by
      intro x hx
      by_contra hne
      have hxw : x ≠ w := by
        intro heq
        exact hne (mem_singleton.mpr heq)
      exact hall ⟨x, hx, hxw⟩
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  obtain ⟨x, hx, hxw⟩ := hSecond
  have hxKH := (mem_filter.mp hx).1
  have hxu := (mem_filter.mp hx).2
  have hxb9 := hOther x hxKH hxw
  have hxc6 := hC6 x hxKH hxw
  have hclosed := thirteen_ten_m3_grade_nine_six_neighbors_closed
    hG hNo14 hAlpha hLow hB hH hm3 (mem_inter.mp hxKH).2 hxb9 hxc6 huH (bare_symm_local hxu)
  omega

#print axioms thirteen_ten_six_spoke_selected_m3_impossible

open Classical in
/-- No `(9,6)` high can occur when the graph has at least three seven-spoke
highs: its sum-44 successor contradicts either m=3 branch. -/
theorem thirteen_ten_six_spoke_root_impossible_of_m_ge_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v : Fin 67} (hv : v ∈ H) (hvb : bareDegree G v = 9)
    (hv6 : spokes G H v = 6)
    (hmLower : 3 ≤ (H.filter (fun x => spokes G H x = 7)).card) : False := by
  have hSpokes : ∀ x ∈ H, spokes G H x ≤ 7 :=
    fun x hx => ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hx
  obtain ⟨K, hK, hK10, hvK, hWidth, hSum, hKeepHigh, hKeep⟩ :=
    thirteen_ten_six_spoke_successor_high_sum_ge_44
      hG hNo14 hAlpha hLow hB hv hvb hv6
  have hmUpper : (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
    by_cases hSel : ∃ x ∈ K ∩ H, spokes G H x = 7
    · exact thirteen_ten_six_spoke_sum44_selected_count_le_three
        hG hNo14 hAlpha hLow hB hH hSpokes hK hK10
        (mem_sdiff.mpr ⟨hv, hvK⟩) hv6 hWidth hKeep hSum hSel
    · have hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7 := by
        intro x hx hx7
        exact hSel ⟨x, hx, hx7⟩
      exact thirteen_ten_seven_spoke_count_le_three
        hG hNo14 hAlpha hLow hB hH hK hK10
        (mem_sdiff.mpr ⟨hv, hvK⟩) hv6 hWidth hKeep hNoSel
  have hm3 : (H.filter (fun x => spokes G H x = 7)).card = 3 := by omega
  by_cases hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7
  · exact thirteen_ten_six_spoke_selected_m3_impossible
      hG hNo14 hAlpha hLow hB hH hSpokes hm3 hK hK10
      (mem_sdiff.mpr ⟨hv, hvK⟩) hvb hv6 hWidth hKeepHigh hKeep hSum hSelected
  · have hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7 := by
      intro x hx hx7
      exact hSelected ⟨x, hx, hx7⟩
    exact thirteen_ten_six_spoke_zero_selected_m3_impossible
      hG hNo14 hAlpha hLow hB hH hSpokes hK hK10
      (mem_sdiff.mpr ⟨hv, hvK⟩) hv6 hWidth hKeep hSum hNoSel hm3

#print axioms thirteen_ten_six_spoke_root_impossible_of_m_ge_three

end

end Erdos151.Order67.ElevenHighThirteen
