import Order67ThirteenHighTwelveElevenThreeLocalUniqueTenSixExternal

/-! Independent external triples have no six-spoke grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_external_triple_nine_seven_has_old_neighbor
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hwT : w ∈ T) (hw9 : bareDegree G w = 9) (hw7 : spokes G H w = 7) :
    ∃ x ∈ bareRow G u ∩ H, Bare G w x := by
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
  have hwB : w ∉ B := (mem_sdiff.mp (mem_of_mem_erase hwW)).2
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
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) w
  have hIn : 1 ≤ bareContacts G (H ∩ B) w := by omega
  have he : bareContacts G S w = bareContacts G (H ∩ B) w := by rw [inter_comm H B]
  have hp : 0 < (S.filter (Bare G w)).card := by
    change 0 < bareContacts G S w
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hp
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

#print axioms rank_twelve_eleven_three_external_triple_nine_seven_has_old_neighbor
end Erdos151.Order67
