import Order67ThirteenHighTwelveElevenFourUniqueNoExternalD

/-! A grade-ten vertex in an external independent triple meets three old highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_triple_ten_three_old
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hxT : x ∈ T) (hx10 : bareDegree G x = 10) :
    3 ≤ bareContacts G (bareRow G u ∩ H) x ∧ spokes G H x = 5 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hxW := hSub hxT
  have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
  have hxB := (mem_sdiff.mp (mem_of_mem_erase hxW)).2
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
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
    have he : W ∩ T = T := inter_eq_right.mpr hSub
    rw [he, hT3, hW5] at hc
    omega
  have hWcontact : bareContacts G W x ≤ 2 := by
    have hs : W.filter (Bare G x) ⊆ W \ T := by
      intro y hy
      have hxy := (mem_filter.mp hy).2
      have hyT : y ∉ T := fun hyT => hInd hxT hyT hxy.1.ne hxy.1
      exact mem_sdiff.mpr ⟨ (mem_filter.mp hy).1, hyT ⟩
    have hc := card_le_card hs
    change bareContacts G W x ≤ (W \ T).card at hc
    omega
  have hOutsideContact : bareContacts G (H \ B) x ≤ 2 := by
    have hs : (H \ B).filter (Bare G x) ⊆ W.filter (Bare G x) := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      have hyu : y ≠ u := by
        intro he
        subst y
        exact hxB (mem_filter.mpr ⟨ mem_univ _, ⟨ hxy.1.symm, fun ⟨ z, huz, hxz ⟩ => hxy.2 ⟨ z, hxz, huz ⟩ ⟩ ⟩)
      exact mem_filter.mpr ⟨ mem_erase.mpr ⟨ hyu, hyH ⟩, hxy ⟩
    have hc := card_le_card hs
    change bareContacts G (H \ B) x ≤ bareContacts G W x at hc
    omega
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
  have hn6 : spokes G H x ≠ 6 := fun he =>
    rank_twelve_eleven_four_unique_hub_no_external_ten_six c hH hAlpha hSpokes huH hu11 hu4 hUnique hxW hx10 he
  have hc := (bare_row_cut (G := G) (H := H) x).1
  have he := (bare_row_cut (G := G) (H := H) x).2
  have hp := bareContacts_partition (I := H) (H := B) (G := G) x
  have hOld : bareContacts G S x = bareContacts G (H ∩ B) x := by rw [inter_comm H B]
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ y ∈ W, (bareContacts G S y - 2)) ≤ 1 at hCross
  have hxCross := single_le_sum (s := W) (f := fun y => bareContacts G S y - 2)
    (fun _ _ => Nat.zero_le _) hxW
  have hsCap := hSpokes x hxH
  change 3 ≤ bareContacts G S x ∧ spokes G H x = 5
  omega

#print axioms rank_twelve_eleven_four_unique_hub_triple_ten_three_old
end Erdos151.Order67
