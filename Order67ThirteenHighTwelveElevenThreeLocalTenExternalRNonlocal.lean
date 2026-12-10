import Order67ThirteenHighTwelveElevenThreeLocalTenSpokeCount

/-! An external (10,5) has a nonlocal bare ten in the old-ten branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_ten_old_external_ten_five_nonlocal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) : ¬ OrdinaryLocal G (bareRow G w) := by
  intro hLocal
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let C := bareRow G w
  let T := C ∩ H
  let D := S.filter fun x => bareDegree G x = 10
  have hTen := rank_twelve_eleven_three_ten_old_high_forces_external_independent c hH hAlpha hSpokes
    huH hu11 hu3 hs hs10
  have hD2 : D.card ≤ 2 := rank_twelve_eleven_three_at_most_two_ten_old_highs c hH hAlpha hSpokes huH hu11 hu3
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hwu := ne_of_mem_erase hw
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hwC : w ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have huC : u ∉ C := by
    intro huC
    have hwu' := (mem_filter.mp huC).2
    exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwu'.1.symm, fun ⟨x, hux, hwx⟩ => hwu'.2 ⟨x, hwx, hux⟩⟩⟩)
  have hT5 : T.card = 5 := by
    have hh := (bare_row_cut (G := G) (H := H) w).1
    change T.card + spokes G H w = bareDegree G w at hh
    omega
  have hTsub : T ⊆ S := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hwx := (mem_filter.mp hxC).2
    have hxu : x ≠ u := fun he => huC (he ▸ hxC)
    have hxB : x ∈ B := by
      by_contra hn
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩
      exact hTen.2.1 hw hxW hwx.1.ne hwx.1
    exact mem_inter.mpr ⟨hxB, hxH⟩
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x ∈ D then 1 else 0) := by
    intro x hx
    have hxS := hTsub hx
    have hxH := (mem_inter.mp hxS).2
    have hux := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hCap := rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu3 hxH hux
    by_cases hxD : x ∈ D
    · simp only [hxD, ite_true]
      omega
    · have hn : bareDegree G x ≠ 10 := fun he => hxD (mem_filter.mpr ⟨hxS, he⟩)
      simp only [hxD, ite_false, add_zero]
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hDCard : (T.filter (· ∈ D)).card ≤ 2 := by
    have hh := card_le_card (show T.filter (· ∈ D) ⊆ D from fun x hx => (mem_filter.mp hx).2)
    omega
  have hLow := sum_le_sum (s := C \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter C H
  change (C \ H).card + T.card = C.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show C ∩ H ⊆ C from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ C \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have huContacts : 5 ≤ bareContacts G C u := by
    have hs : T ⊆ C.filter (Bare G u) := by
      intro x hx
      have hxS := hTsub hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hxS).1).2⟩
    have hh := card_le_card hs
    change T.card ≤ bareContacts G C u at hh
    omega
  have hwContacts : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hPair : ({u,w} : Finset (Fin 67)) ⊆ univ \ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, huC⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hwC⟩
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({u,w} : Finset (Fin 67))) (t := univ \ C)
    (f := fun x => bareContacts G C x - 2) hPair (fun _ _ _ => Nat.zero_le _)
  simp [hwu.symm] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
  have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
  omega

#print axioms rank_twelve_eleven_three_ten_old_external_ten_five_nonlocal
end Erdos151.Order67
