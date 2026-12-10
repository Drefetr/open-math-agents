import Order67ThirteenHighTwelveElevenThreeLocalNoAGradeCap

/-! Two retained (9,6) spokes cannot lead to a local eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_two_old_t_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q a b : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqW : q ∈ (H \ bareRow G u).erase u)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) q) (hTotal : 7 ≤ bareContacts G I q)
    (ha : a ∈ I ∩ H) (hb : b ∈ I ∩ H) (hab : a ≠ b)
    (ha6 : spokes G H a = 6) (hb6 : spokes G H b = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let R := T ∩ S
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hqH hI hI11 hRet
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  have huI : u ∉ I := by
    intro huI
    have hh := single_le_sum (s := T) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxH (fun he => huI (he ▸ hxI))
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hLocal := retained_contacts_local_of_successor_cap hqH hI (k := 2) (by omega)
    (fun K hK hKsize hqK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hqK)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card ≤ 6 at hWidth
  have hT6 : T.card = 6 := by omega
  have hEqSum : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, 9 := by
    simp only [sum_const, smul_eq_mul, hT6]
    omega
  have hAll9 := (sum_eq_sum_iff_of_le hEach).mp hEqSum
  have hRsub : R ⊆ ({a,b} : Finset (Fin 67)) := by
    intro x hx
    have hxT := (mem_inter.mp hx).1
    have hxS := (mem_inter.mp hx).2
    by_contra hn
    have hxa : x ≠ a := by intro he; apply hn; simp [he]
    have hxb : x ≠ b := by intro he; apply hn; simp [he]
    have hx9 := hAll9 x hxT
    have hxNot7 : spokes G H x ≠ 7 := fun he => hNoA x hxS ⟨hx9, he⟩
    have hxCap := hSpokes x (mem_inter.mp hxT).2
    have hThree : ({a,b,x} : Finset (Fin 67)) ⊆ T := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hh := sum_le_sum_of_subset_of_nonneg (s := ({a,b,x} : Finset (Fin 67))) (t := T)
      (f := fun y => 7 - spokes G H y) hThree (fun _ _ _ => Nat.zero_le _)
    simp [hab, hxa.symm, hxb.symm] at hh
    omega
  have hR2 : R.card ≤ 2 := by
    have hh := card_le_card hRsub
    simp [hab] at hh
    exact hh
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
  have hWE3 : (W.erase q).card = 3 := by rw [card_erase_of_mem hqW, hW4]
  have hSub : T \ S ⊆ W.erase q := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxI := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxB : x ∉ B := by
      intro hxB
      exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxB, hxH⟩)
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxq : x ≠ q := fun he => hqI (he ▸ hxI)
    exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
  have hOut := card_le_card hSub
  rw [hWE3] at hOut
  have hPartT := card_sdiff_add_card_inter T S
  change (T \ S).card + R.card = T.card at hPartT
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_two_old_t_eleven_impossible
end Erdos151.Order67
