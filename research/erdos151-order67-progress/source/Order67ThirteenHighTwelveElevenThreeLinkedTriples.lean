import Order67ThirteenHighTwelveElevenThreeExternalRow

/-! Two linked (10,6) triples forced by an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- A (10,6) neighbor of an (11,3) hub forces two triples of (10,6) highs,
one inside and one outside the hub row, with all nine cross edges bare. -/
theorem rank_twelve_eleven_three_ten_six_neighbor_forces_linked_triples
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) :
    ∃ T U : Finset (Fin 67), ∃ r ∈ (H \ bareRow G u).erase u,
      T.card = 3 ∧ U.card = 3 ∧ T ⊆ (H \ bareRow G u).erase u ∧
      U ⊆ bareRow G u ∩ H ∧ r ∉ T ∧ bareDegree G r = 11 ∧
      (∀ w ∈ T, bareDegree G w = 10 ∧ spokes G H w = 6 ∧ Bare G w r) ∧
      (∀ x ∈ U, bareDegree G x = 10 ∧ spokes G H x = 6) ∧
      ∀ w ∈ T, ∀ x ∈ U, Bare G w x := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  obtain ⟨T, r, hrW, hT3, hTsub, hrT, hr11, hTGrade⟩ :=
    rank_twelve_eleven_three_ten_six_neighbor_forces_second_hub c hH hAlpha hSpokes
      huH hu11 hu3 hqH huq hq10 hq6
  change r ∈ W at hrW
  change T ⊆ W at hTsub
  have hrH := (mem_sdiff.mp (mem_of_mem_erase hrW)).1
  have hrB := (mem_sdiff.mp (mem_of_mem_erase hrW)).2
  have hr4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hrH hr11
  have hTsubErase : T ⊆ W.erase r := by
    intro w hw
    exact mem_erase.mpr ⟨fun he => hrT (he ▸ hw), hTsub hw⟩
  have hWErase3 : (W.erase r).card = 3 := by rw [card_erase_of_mem hrW, hW4]
  have hTEq : T = W.erase r := eq_of_subset_of_card_le hTsubErase (by omega)
  have hTind : G.IsIndepSet T := by
    have hrRow := bare_row_independent (G := G) r
    have hs : T ⊆ bareRow G r := by
      intro w hw
      have hwr := (hTGrade w hw).2.2
      exact mem_filter.mpr ⟨mem_univ _, ⟨hwr.1.symm, fun ⟨z, hrz, hwz⟩ => hwr.2 ⟨z, hwz, hrz⟩⟩⟩
    exact fun x hx y hy hxy hAdj => hrRow (hs hx) (hs hy) hxy hAdj
  have hOthersInB (w : Fin 67) (hwT : w ∈ T) : (bareRow G w ∩ H).erase r ⊆ B := by
    intro x hx
    have hxr := ne_of_mem_erase hx
    have hxCH := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxCH).2
    have hwx := (mem_filter.mp (mem_inter.mp hxCH).1).2
    by_contra hxB
    by_cases hxu : x = u
    · subst x
      have hwW := hTsub hwT
      have hwB := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwx.1.symm, fun ⟨z, huz, hwz⟩ => hwx.2 ⟨z, hwz, huz⟩⟩⟩)
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hxT : x ∈ T := by rw [hTEq]; exact mem_erase.mpr ⟨hxr, hxW⟩
      exact hTind hwT hxT hwx.1.ne hwx.1
  obtain ⟨w0, hw0T⟩ := card_pos.mp (by omega : 0 < T.card)
  let U := (bareRow G w0 ∩ H).erase r
  have hw0W := hTsub hw0T
  have hw0H := (mem_sdiff.mp (mem_of_mem_erase hw0W)).1
  have hw0r := (hTGrade w0 hw0T).2.2
  have hw010 := (hTGrade w0 hw0T).1
  have hw06 := (hTGrade w0 hw0T).2.1
  have hw0rSym : Bare G r w0 := ⟨hw0r.1.symm, fun ⟨z, hrz, hwz⟩ => hw0r.2 ⟨z, hwz, hrz⟩⟩
  have hLocal := rank_twelve_eleven_ten_six_neighbor_bare_row_local c hH hAlpha hSpokes
    hrH hr11 hr4 hw0H hw0rSym hw010 hw06
  have hUsubB : U ⊆ B := hOthersInB w0 hw0T
  have hCap : ∀ x ∈ U, bareDegree G x ≤ 10 := by
    intro x hx
    have hxCH := mem_of_mem_erase hx
    exact rank_twelve_eleven_three_neighbor_grade_le_ten c hH hAlpha hSpokes huH hu11 hu3
      (mem_inter.mp hxCH).2 (mem_filter.mp (hUsubB hx)).2
  have hUGrade10 := rank_twelve_local_ten_six_unique_eleven_other_highs_ten c hw0H hw010 hw06
    hrH hw0r hr11 hLocal hCap
  have hrCH : r ∈ bareRow G w0 ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw0r⟩, hrH⟩
  have hU3 : U.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) w0).1
    change (bareRow G w0 ∩ H).card + spokes G H w0 = bareDegree G w0 at hc
    change ((bareRow G w0 ∩ H).erase r).card = 3
    rw [card_erase_of_mem hrCH]
    omega
  have hUsub : U ⊆ B ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨hUsubB hx, (mem_inter.mp (mem_of_mem_erase hx)).2⟩
  have hUD : ∀ x ∈ U, bareDegree G x = 10 ∧ spokes G H x = 6 := by
    intro x hx
    have hxCH := mem_of_mem_erase hx
    have hxH := (mem_inter.mp hxCH).2
    have hux := (mem_filter.mp (hUsubB hx)).2
    have hw0x := (mem_filter.mp (mem_inter.mp hxCH).1).2
    have hx10 := hUGrade10 x hx
    exact ⟨hx10, rank_twelve_eleven_three_grade_ten_shared_bare_edge_spokes_six c hH hAlpha hSpokes
      hu11 hu3 hxH hux hx10 hrH hrB hw0x hw0r⟩
  have hCross (w : Fin 67) (hw : w ∈ T) (x : Fin 67) (hx : x ∈ U) : Bare G w x := by
    let V := (bareRow G x ∩ H).erase u
    have hxH := (mem_inter.mp (hUsub hx)).2
    have hux := (mem_filter.mp (hUsubB hx)).2
    have hx10 := (hUD x hx).1
    have hx6 := (hUD x hx).2
    have hProfile := rank_twelve_eleven_three_ten_six_neighbor_three_ten_six_highs c hH hAlpha hSpokes
      huH hu11 hu3 hxH hux hx10 hx6
    have hV3 : V.card = 3 := hProfile.1
    have hVsub : V ⊆ W.erase r := by
      intro y hy
      have hyu := ne_of_mem_erase hy
      have hyCH := mem_of_mem_erase hy
      have hyH := (mem_inter.mp hyCH).2
      have hxy := (mem_filter.mp (mem_inter.mp hyCH).1).2
      have hyB : y ∉ B := fun hyB => (bare_row_independent (G := G) u) (hUsubB hx) hyB hxy.1.ne hxy.1
      have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
      have hyr : y ≠ r := by
        intro he
        subst y
        have hy10 := (hProfile.2 r hy).1
        omega
      exact mem_erase.mpr ⟨hyr, hyW⟩
    have hVEq : V = W.erase r := eq_of_subset_of_card_le hVsub (by omega)
    have hwV : w ∈ V := by rw [hVEq, ← hTEq]; exact hw
    have hxw : Bare G x w := (mem_filter.mp (mem_inter.mp (mem_of_mem_erase hwV)).1).2
    exact ⟨hxw.1.symm, fun ⟨z, hwz, hxz⟩ => hxw.2 ⟨z, hxz, hwz⟩⟩
  exact ⟨T, U, r, hrW, hT3, hU3, hTsub, hUsub, hrT, hr11, hTGrade, hUD, hCross⟩

#print axioms rank_twelve_eleven_three_ten_six_neighbor_forces_linked_triples
end Erdos151.Order67
