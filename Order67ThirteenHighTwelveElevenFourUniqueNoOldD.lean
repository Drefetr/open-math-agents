import Order67ThirteenHighTwelveElevenFourUniqueExternalDHub

/-! An old (10,6) spoke is impossible for a unique (11,4) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_no_old_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hqH : q ∈ H) (huq : Bare G u q) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := (bareRow G q ∩ H).erase u
  have hProf := rank_twelve_eleven_four_unique_hub_ten_six_has_two_ten_six_spokes
    c hH hAlpha hSpokes huH hu11 hu4 hUnique hqH huq hq10 hq6
  change T.card = 3 ∧ (∀ x ∈ T, bareDegree G x = 10) ∧
    2 ≤ (T.filter (fun x => spokes G H x = 6)).card at hProf
  have hBind : G.IsIndepSet B := bare_row_independent u
  have hqB : q ∈ B := mem_filter.mpr ⟨ mem_univ _, huq ⟩
  have hTsub : T ⊆ W := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxQ := mem_of_mem_erase hx
    have hqx := (mem_filter.mp (mem_inter.mp hxQ).1).2
    have hxH := (mem_inter.mp hxQ).2
    have hxB : x ∉ B := fun hxB => hBind hqB hxB hqx.1.ne hqx.1
    exact mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩
  obtain ⟨ w, hw ⟩ := card_pos.mp (by omega : 0 < (T.filter (fun x => spokes G H x = 6)).card)
  have hwT := (mem_filter.mp hw).1
  have hw6 := (mem_filter.mp hw).2
  have hw10 := hProf.2.1 w hwT
  have hwW := hTsub hwT
  have hqw := (mem_filter.mp (mem_inter.mp (mem_of_mem_erase hwT)).1).2
  have hwq : Bare G w q := ⟨ hqw.1.symm, fun ⟨ z, hwz, hqz ⟩ => hqw.2 ⟨ z, hqz, hwz ⟩ ⟩
  obtain ⟨ I, hI, hLocal, hI11, hI6, huI, hKeep, hRet, hTotal, hTypes ⟩ :=
    rank_twelve_eleven_four_unique_hub_external_d_successor c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hwW hw10 hw6
  have hqI : q ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hwq ⟩, hqH ⟩)
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hwu := ne_of_mem_erase hwW
  have hHub := rank_twelve_eleven_four_external_d_successor_hub_contacts c hH hAlpha hSpokes
    hwH hwu hI hLocal hI11 (by omega) huI hRet hTotal
  let A := I ∩ S
  have hA2 : A.card ≤ 2 := by
    have hs : A ⊆ I.filter (Bare G u) := by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxS := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨ hxI, (mem_filter.mp (mem_inter.mp hxS).1).2 ⟩
    have hh := card_le_card hs
    change A.card ≤ bareContacts G I u at hh
    omega
  have huB : u ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hS7 : S.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS7, hH] at hc
    omega
  have hW5 : W.card = 5 := by
    change ((H \ B).erase u).card = 5
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hWminus : (W \ T).card = 2 := by
    have hc := card_sdiff_add_card_inter W T
    have he : W ∩ T = T := inter_eq_right.mpr hTsub
    rw [he, hProf.1, hW5] at hc
    omega
  have hSub : I ∩ H ⊆ A ∪ (W \ T) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxB : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨ hxI, mem_inter.mpr ⟨ hxB, hxH ⟩ ⟩)
    · have hxu : x ≠ u := fun he => huI (he ▸ hxI)
      have hxW : x ∈ W := mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩
      have hxT : x ∉ T := by
        intro hxT
        have hqx := (mem_filter.mp (mem_inter.mp (mem_of_mem_erase hxT)).1).2.1
        exact hI hqI hxI hqx.ne hqx
      exact mem_union_right _ (mem_sdiff.mpr ⟨ hxW, hxT ⟩)
  have hc := card_le_card hSub
  have hUnion := card_union_le A (W \ T)
  omega

#print axioms rank_twelve_eleven_four_unique_hub_no_old_ten_six
end Erdos151.Order67
