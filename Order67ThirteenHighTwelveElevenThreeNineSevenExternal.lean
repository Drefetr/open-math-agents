import Order67ThirteenHighTwelveElevenThreeNineSevenRetained

/-! External degree of a high spoke in the (9,7) probe. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- The other high spoke of a (9,7) bare neighbor of an (11,3) hub has at most
one bare high contact inside the hub's four-vertex external set. -/
theorem rank_twelve_eleven_three_nine_seven_other_spoke_external_degree_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hqH : q ∈ H) (hqv : Bare G v q) (hqu : q ≠ u) :
    bareContacts G ((H \ bareRow G u).erase u) q ≤ 1 := by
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
  obtain ⟨T, hT3, hTind, hTsub, hContains, _, _⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu3 hvH huv hv9 hv7
  change T ⊆ W at hTsub
  have hqT : q ∈ T := hContains q (mem_erase.mpr ⟨hqu, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hqv⟩, hqH⟩⟩)
  have hRemain : (W \ T).card = 1 := by
    have hc := card_sdiff_add_card_inter W T
    rw [inter_eq_right.mpr hTsub, hT3, hW4] at hc
    omega
  have hSub : W.filter (Bare G q) ⊆ W \ T := by
    intro x hx
    have hxW := (mem_filter.mp hx).1
    have hqx := (mem_filter.mp hx).2.1
    have hxT : x ∉ T := fun hxT => hTind hqT hxT hqx.ne hqx
    exact mem_sdiff.mpr ⟨hxW, hxT⟩
  have hc := card_le_card hSub
  change (W.filter (Bare G q)).card ≤ (W \ T).card at hc
  change (W.filter (Bare G q)).card ≤ 1
  omega

#print axioms rank_twelve_eleven_three_nine_seven_other_spoke_external_degree_le_one
end Erdos151.Order67
