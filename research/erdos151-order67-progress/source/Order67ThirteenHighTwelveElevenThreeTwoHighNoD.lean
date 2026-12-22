import Order67ThirteenHighTwelveElevenThreeTwoHighLargeGeometry

/-! Excluding external (10,6) highs in the two-new-high case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_two_new_high_no_external_ten_six
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hwW : w ∈ (H \ bareRow G u).erase u)
    (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let C := bareRow G w
  let S := C ∩ H
  let T := S ∩ B
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
  have hwu := ne_of_mem_erase hwW
  have hProbe := rank_twelve_eleven_three_large_external_sees_old_nine_and_has_external_degree_one c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hwW (by omega)
  have hExt : bareContacts G W w ≤ 1 := hProbe.2
  have hNew := rank_twelve_eleven_three_successor_selects_exactly_two_new_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < ((J ∩ H) \ bareRow G u).card)
  have hqJ := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqB := (mem_sdiff.mp hq).2
  have hOutside : bareContacts G (H \ B) w ≤ 1 := by
    have hs : (H \ B).filter (Bare G w) ⊆ W.filter (Bare G w) := by
      intro x hx
      have hxOut := (mem_filter.mp hx).1
      have hwx := (mem_filter.mp hx).2
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, hxOut⟩, hwx⟩
    have hc := card_le_card hs
    change bareContacts G (H \ B) w ≤ bareContacts G W w at hc
    omega
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change S.card + spokes G H w = bareDegree G w at hCut
  change S.card = bareContacts G H w at hCut2
  have hPartContacts := bareContacts_partition (I := H) (H := B) (G := G) w
  have hIn : 3 ≤ bareContacts G (H ∩ B) w := by omega
  have hEq : bareContacts G S u = bareContacts G (H ∩ B) w := by
    unfold bareContacts
    congr 1
    ext x
    simp only [S, B, C, bareRow, mem_filter, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hwx, hxH⟩, hux⟩
      exact ⟨⟨hxH, hux⟩, hwx⟩
    · rintro ⟨⟨hxH, hux⟩, hwx⟩
      exact ⟨⟨hwx, hxH⟩, hux⟩
  have hLocal := rank_twelve_ten_six_three_shared_high_contacts_bare_row_local c hH hAlpha hSpokes
    hwH (Ne.symm hwu) hw10 hw6 (by change 3 ≤ bareContacts G S u; omega)
  change OrdinaryLocal G C at hLocal
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hwC : w ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS4 : S.card = 4 := by omega
  have hT3 : 3 ≤ T.card := by
    have hs : (H ∩ B).filter (Bare G w) ⊆ T := by
      intro x hx
      have hxHB := (mem_filter.mp hx).1
      have hwx := (mem_filter.mp hx).2
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwx⟩, (mem_inter.mp hxHB).1⟩,
        (mem_inter.mp hxHB).2⟩
    have hc := card_le_card hs
    change bareContacts G (H ∩ B) w ≤ T.card at hc
    omega
  have hEach : ∀ x ∈ S, bareDegree G x + (if x ∈ B then 2 else 0) ≤ 11 := by
    intro x hx
    by_cases hxB : x ∈ B
    · have hb := rank_twelve_eleven_three_new_high_old_high_grade_le_nine c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hqJ hqH hqB (mem_inter.mp hx).2 (mem_filter.mp hxB).2
      simp only [if_pos hxB]
      omega
    · have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
      simpa [hxB] using hb
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul] at hHigh
  have hTEq : S.filter (· ∈ B) = T := by ext x; simp [T]
  rw [hTEq] at hHigh
  have hLow := sum_le_sum (s := C \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter C H
  change (C \ H).card + S.card = C.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show C ∩ H ⊆ C from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ C \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hwC⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
  have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
  omega

#print axioms rank_twelve_eleven_three_two_new_high_no_external_ten_six
end Erdos151.Order67
