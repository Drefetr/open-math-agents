import Order67ThirteenHighTwelveElevenThreeLocalUniqueTenSixExternal

/-! Independent external triples have no six-spoke grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_triple_no_ten_six
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hwT : w ∈ T) (hw10 : bareDegree G w = 10) (hw6 : spokes G H w = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hWminus : (W \ T).card = 1 := by
    have hc := card_sdiff_add_card_inter W T
    have he : W ∩ T = T := inter_eq_right.mpr hSub
    rw [he, hT3, hW4] at hc
    omega
  have hContacts : bareContacts G W w ≤ 1 := by
    have hs : W.filter (Bare G w) ⊆ W \ T := by
      intro x hx
      have hwx := (mem_filter.mp hx).2
      have hxT : x ∉ T := fun hxT => hInd hwT hxT hwx.1.ne hwx.1
      exact mem_sdiff.mpr ⟨ (mem_filter.mp hx).1, hxT ⟩
    have hc := card_le_card hs
    change bareContacts G W w ≤ (W \ T).card at hc
    omega
  have hwW := hSub hwT
  exact rank_twelve_eleven_three_unique_hub_external_ten_six_has_two_external_contacts c hH hAlpha hSpokes
    huH hu11 hu3 hUnique (mem_sdiff.mp (mem_of_mem_erase hwW)).1 (ne_of_mem_erase hwW)
    (mem_sdiff.mp (mem_of_mem_erase hwW)).2 hContacts hw10 hw6

#print axioms rank_twelve_eleven_three_unique_hub_external_triple_no_ten_six
end Erdos151.Order67
