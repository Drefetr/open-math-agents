import Order67ThirteenHighTwelveElevenFourUniqueRowSaturated

/-! The forced external triple is the non-neighborhood of its grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_external_triple_geometry
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) :
    ((H \ bareRow G u).erase u).filter (Bare G q) =
      ((H \ bareRow G u).erase u) \ T := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hqW := hSub hqT
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hp := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ x ∈ W, (bareContacts G S x - 2)) ≤ 1 at hCross
  have hqEx := single_le_sum (s := W) (f := fun x => bareContacts G S x - 2)
    (fun _ _ => Nat.zero_le _) hqW
  have hqLower := hp.1
  change 3 ≤ bareContacts G S q at hqLower
  have hOld3 : bareContacts G S q = 3 := by omega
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
  have hSubContacts : W.filter (Bare G q) ⊆ W \ T := by
    intro x hx
    have hqx := (mem_filter.mp hx).2
    have hxT : x ∉ T := fun hxT => hInd hqT hxT hqx.1.ne hqx.1
    exact mem_sdiff.mpr ⟨ (mem_filter.mp hx).1, hxT ⟩
  have hOutsideEq : bareContacts G (H \ B) q = bareContacts G W q := by
    change ((H \ B).filter (Bare G q)).card = (W.filter (Bare G q)).card
    congr 1
    ext x
    simp only [W, mem_filter, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨ ⟨ hxH, hxB ⟩, hqx ⟩
      have hxu : x ≠ u := by
        intro he
        subst x
        exact hqB (mem_filter.mpr ⟨ mem_univ _, ⟨ hqx.1.symm, fun ⟨ z, huz, hqz ⟩ => hqx.2 ⟨ z, hqz, huz ⟩ ⟩ ⟩)
      exact ⟨ ⟨ hxu, hxH, hxB ⟩, hqx ⟩
    · rintro ⟨ ⟨ _, hxH, hxB ⟩, hqx ⟩
      exact ⟨ ⟨ hxH, hxB ⟩, hqx ⟩
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) q
  have hOld : bareContacts G S q = bareContacts G (H ∩ B) q := by rw [inter_comm H B]
  have hc := (bare_row_cut (G := G) (H := H) q).1
  have he := (bare_row_cut (G := G) (H := H) q).2
  have hContact2 : bareContacts G W q = 2 := by omega
  change W.filter (Bare G q) = W \ T
  apply eq_of_subset_of_card_le hSubContacts
  change (W \ T).card ≤ bareContacts G W q
  omega

#print axioms rank_twelve_eleven_four_unique_hub_external_triple_geometry
end Erdos151.Order67
