import Order67ThirteenHighTwelveElevenThreeTripleCross

/-! Excluding (10,6) high neighbors of an (11,3) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- A rank-twelve (11,3) high has no (10,6) high bare neighbor. -/
theorem rank_twelve_eleven_three_no_ten_six_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hB : G.IsIndepSet B := bare_row_independent u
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
  obtain ⟨T, U, r, hrW, hT3, hU3, hTsub, hUsub, hrT, hr11, hTGrade, hUGrade, hCross⟩ :=
    rank_twelve_eleven_three_ten_six_neighbor_forces_linked_triples c hH hAlpha hSpokes
      huH hu11 hu3 hqH huq hq10 hq6
  change r ∈ W at hrW
  change T ⊆ W at hTsub
  change U ⊆ B ∩ H at hUsub
  have hrH := (mem_sdiff.mp (mem_of_mem_erase hrW)).1
  have hrB := (mem_sdiff.mp (mem_of_mem_erase hrW)).2
  have hru : r ≠ u := ne_of_mem_erase hrW
  have hur : u ≠ r := Ne.symm hru
  have hr4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hrH hr11
  have huNotT : u ∉ T := fun h => ne_of_mem_erase (hTsub h) rfl
  have huNotU : u ∉ U := fun h => huB (mem_inter.mp (hUsub h)).1
  have hrNotU : r ∉ U := fun h => hrB (mem_inter.mp (hUsub h)).1
  have hTH : T ⊆ H := fun x hx => (mem_sdiff.mp (mem_of_mem_erase (hTsub hx))).1
  have hUH : U ⊆ H := fun x hx => (mem_inter.mp (hUsub hx)).2
  have hTU : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU =>
    (mem_sdiff.mp (mem_of_mem_erase (hTsub hxT))).2 (mem_inter.mp (hUsub hxU)).1
  have hTEq : T = W.erase r := by
    have hs : T ⊆ W.erase r := fun x hx => mem_erase.mpr ⟨fun he => hrT (he ▸ hx), hTsub hx⟩
    have hc : (W.erase r).card = 3 := by rw [card_erase_of_mem hrW, hW4]
    exact eq_of_subset_of_card_le hs (by omega)
  have hTrow : ∀ y ∈ T, ∀ x ∈ H, Bare G y x → x = r ∨ x ∈ U := by
    intro y hyT x hxH hyx
    have hyH := hTH hyT
    have hyGrade := hTGrade y hyT
    have hSub : insert r U ⊆ bareRow G y ∩ H := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzU
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyGrade.2.2⟩, hrH⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hCross y hyT z hzU⟩, hUH hzU⟩
    have hCard : (insert r U).card = 4 := by rw [card_insert_of_notMem hrNotU, hU3]
    have hRow4 : (bareRow G y ∩ H).card = 4 := by
      have hc := (bare_row_cut (G := G) (H := H) y).1
      change (bareRow G y ∩ H).card + spokes G H y = bareDegree G y at hc
      omega
    have he : insert r U = bareRow G y ∩ H := eq_of_subset_of_card_le hSub (by omega)
    have hxRow : x ∈ bareRow G y ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyx⟩, hxH⟩
    rw [← he] at hxRow
    exact mem_insert.mp hxRow
  have hUrow : ∀ y ∈ U, ∀ x ∈ H, Bare G y x → x = u ∨ x ∈ T := by
    intro y hyU x hxH hyx
    have hyH := hUH hyU
    have hyGrade := hUGrade y hyU
    have hSub : insert u T ⊆ bareRow G y ∩ H := by
      intro z hz
      rcases mem_insert.mp hz with hzEq | hzT
      · rw [hzEq]
        have huy : Bare G u y := (mem_filter.mp (mem_inter.mp (hUsub hyU)).1).2
        have hyu : Bare G y u := ⟨huy.1.symm, fun ⟨t, hyt, hut⟩ => huy.2 ⟨t, hut, hyt⟩⟩
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyu⟩, huH⟩
      · have hzy := hCross z hzT y hyU
        have hyz : Bare G y z := ⟨hzy.1.symm, fun ⟨t, hyt, hzt⟩ => hzy.2 ⟨t, hzt, hyt⟩⟩
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyz⟩, hTH hzT⟩
    have hCard : (insert u T).card = 4 := by rw [card_insert_of_notMem huNotT, hT3]
    have hRow4 : (bareRow G y ∩ H).card = 4 := by
      have hc := (bare_row_cut (G := G) (H := H) y).1
      change (bareRow G y ∩ H).card + spokes G H y = bareDegree G y at hc
      omega
    have he : insert u T = bareRow G y ∩ H := eq_of_subset_of_card_le hSub (by omega)
    have hxRow : x ∈ bareRow G y ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hyx⟩, hxH⟩
    rw [← he] at hxRow
    exact mem_insert.mp hxRow
  have hRest : ∀ y ∈ H, y ≠ u → y ≠ r → y ∉ T → y ∉ U →
      ∀ x ∈ H, Bare G y x → x = u ∨ x = r := by
    intro y hyH hyu hyr hyT hyU x hxH hyx
    have hyB : y ∈ B := by
      by_contra hyB
      have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
      have hyT' : y ∈ T := by rw [hTEq]; exact mem_erase.mpr ⟨hyr, hyW⟩
      exact hyT hyT'
    have hxB : x ∉ B := fun hxB => hB hyB hxB hyx.1.ne hyx.1
    by_cases hxu : x = u
    · exact Or.inl hxu
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      by_cases hxr : x = r
      · exact Or.inr hxr
      · have hxT : x ∈ T := by rw [hTEq]; exact mem_erase.mpr ⟨hxr, hxW⟩
        have hxy : Bare G x y := ⟨hyx.1.symm, fun ⟨z, hxz, hyz⟩ => hyx.2 ⟨z, hyz, hxz⟩⟩
        rcases hTrow x hxT y hyH hxy with he | hyU'
        · exact (hyr he).elim
        · exact (hyU hyU').elim
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hMax.isIndepSet
  have hI12 : I.card = 12 := hMax.card_eq.trans hAlpha
  exact rank_twelve_linked_triples_no_maximum_with_support c hH hAlpha hSpokes
    huH hu3 hrH hr11 hr4 huNotT huNotU hrT hrNotU hur hT3 hU3 hTH hUH hTU
    (fun x hx => (hTGrade x hx).2.1) (fun x hx => (hUGrade x hx).2)
    hI hI12 hCross hTrow hUrow hRest

#print axioms rank_twelve_eleven_three_no_ten_six_neighbor
end Erdos151.Order67
