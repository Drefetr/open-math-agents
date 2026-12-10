import Order67ThirteenHighTwelveElevenThreeLocalTenExternalRExclude

/-! A unique hub has no old grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10) : False := by
  obtain ⟨ y, hy, hy9, hy7 ⟩ := rank_twelve_eleven_three_unique_hub_has_old_nine_seven
    c hH hAlpha hSpokes huH hu11 hu3 hUnique
  have huy := (mem_filter.mp (mem_inter.mp hy).1).2
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten
      c hH hAlpha hSpokes huH hu11 hu3 (mem_inter.mp hy).2 huy hy9 hy7
  let S := I ∩ H
  let T := S.erase u
  let W := (H \ bareRow G u).erase u
  have huS : u ∈ S := mem_inter.mpr ⟨ huI, huH ⟩
  have hT3 : T.card = 3 := by
    change ((I ∩ H).erase u).card = 3
    rw [card_erase_of_mem huS, hWidth]
  have hTsub : T ⊆ W := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxIH := mem_of_mem_erase hx
    have hxI := (mem_inter.mp hxIH).1
    have hxH := (mem_inter.mp hxIH).2
    have hxB : x ∉ bareRow G u := by
      intro hxB
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩
  have hBudget := rank_twelve_eleven_three_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu3 (mem_inter.mp hy).2 hI hLocal hI10 hWidth huI hRet hTotal
  have hEach : ∀ x ∈ T, 3 * bareDegree G x ≤ 27 + (7 - spokes G H x) := by
    intro x hx
    have hxW := hTsub hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have hxu := ne_of_mem_erase hxW
    have hc := hUnique x hxH hxu
    have hp := hSpokes x hxH
    by_cases hb : bareDegree G x = 10
    · have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hb
      have hn6 : spokes G H x ≠ 6 := fun he =>
        rank_twelve_eleven_three_unique_hub_ten_old_no_external_ten_six c hH hAlpha hSpokes
          huH hu11 hu3 hUnique hs hs10 hxW hb he
      have hn5 : spokes G H x ≠ 5 := fun he =>
        rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_impossible c hH hAlpha hSpokes
          huH hu11 hu3 hUnique hs hs10 hxW hb he
      omega
    · omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hSum
  have hGrades : (∑ x ∈ T, bareDegree G x) ≤ 28 := by
    have hDelta := hBudget.2
    change (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 at hDelta
    omega
  have hAll := (rank_twelve_eleven_three_ten_old_high_forces_external_independent
    c hH hAlpha hSpokes huH hu11 hu3 hs hs10).2.2
  have hsI : s ∉ I := by
    intro hsI
    have hus := (mem_filter.mp (mem_inter.mp hs).1).2.1
    exact hI huI hsI hus.ne hus
  have hyI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) y)
  have hys : y ≠ s := by intro he; subst y; omega
  have hContact : 4 ≤ bareContacts G I s := by
    have hsu0 := (mem_filter.mp (mem_inter.mp hs).1).2
    have hsu : Bare G s u := ⟨ hsu0.1.symm, fun ⟨ z, hsz, huz ⟩ => hsu0.2 ⟨ z, huz, hsz ⟩ ⟩
    have hSub : insert u T ⊆ I.filter (Bare G s) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨ huI, hsu ⟩
      · exact mem_filter.mpr ⟨ (mem_inter.mp (mem_of_mem_erase hx)).1, hAll x (hTsub hx) ⟩
    have hh := card_le_card hSub
    have huT : u ∉ T := by simp [T]
    rw [card_insert_of_notMem huT, hT3] at hh
    change 4 ≤ bareContacts G I s at hh
    exact hh
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({y,s} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hys] at hEx
  have hHighSplit := sum_erase_add S (fun x => bareDegree G x) huS
  change (∑ x ∈ T, bareDegree G x) + bareDegree G u = (∑ x ∈ S, bareDegree G x) at hHighSplit
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change S.card = 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_old_ten
end Erdos151.Order67
