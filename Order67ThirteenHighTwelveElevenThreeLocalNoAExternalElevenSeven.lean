import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalElevenSix

/-! Width-seven eleven successors of external (10,5) highs are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_eleven_seven_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (huI : u ∉ I) (hWidth : (I ∩ H).card = 7)
    (hRet : 4 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let R := T ∩ S
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwu := ne_of_mem_erase hwW
  have hwI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) w)
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hWE3 : (W.erase w).card = 3 := by rw [card_erase_of_mem hwW, hW4]
  have hOutsideSub : T \ S ⊆ W.erase w := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxI := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxB : x ∉ B := by
      intro hxB
      exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxB, hxH⟩)
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxw : x ≠ w := fun he => hwI (he ▸ hxI)
    exact mem_erase.mpr ⟨hxw, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
  have hOutsideCap := card_le_card hOutsideSub
  rw [hWE3] at hOutsideCap
  have hPartT := card_sdiff_add_card_inter T S
  have hR4 : 4 ≤ R.card := by change 4 ≤ (T ∩ S).card; change T.card = 7 at hWidth; omega
  change T.card = 7 at hWidth
  have huContacts : 4 ≤ bareContacts G I u := by
    have hs : R ⊆ I.filter (Bare G u) := by
      intro x hx
      have hxT := (mem_inter.mp hx).1
      have hxS := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨(mem_inter.mp hxT).1, (mem_filter.mp (mem_inter.mp hxS).1).2⟩
    have hh := card_le_card hs
    change R.card ≤ bareContacts G I u at hh
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxw : x ≠ w := fun he => hwI (he ▸ hxI)
    by_cases hxB : x ∈ B
    · rcases hTypes.1 x (mem_inter.mpr ⟨hxB, hxH⟩) with h | h <;> omega
    · have hxW : x ∈ W.erase w := mem_erase.mpr ⟨hxw,
        mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
      exact rank_twelve_eleven_three_local_no_a_external_ten_five_other_grade_le_nine c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hNoA hwW hw10 hw5 hxW
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hPair : ({u,w} : Finset (Fin 67)) ⊆ univ \ I := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, huI⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hwI⟩
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({u,w} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2) hPair (fun _ _ _ => Nat.zero_le _)
  simp [hwu.symm] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hEqSum : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, 9 := by
    simp only [sum_const, smul_eq_mul, hWidth]
    omega
  have hAll9 := (sum_eq_sum_iff_of_le hEach).mp hEqSum
  have hRDef : ∀ x ∈ R, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_inter.mp hx).1
    have hxS := (mem_inter.mp hx).2
    have hx9 := hAll9 x hxT
    rcases hTypes.1 x hxS with hLeaf | hT
    · omega
    · omega
  have hSumR := sum_le_sum hRDef
  rw [sum_const, smul_eq_mul, mul_one] at hSumR
  have hSub := sum_le_sum_of_subset_of_nonneg (s := R) (t := T)
    (f := fun x => 7 - spokes G H x) inter_subset_left (fun _ _ _ => Nat.zero_le _)
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hwH hI hI11 hRet
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 at hDelta
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_eleven_seven_impossible
end Erdos151.Order67
