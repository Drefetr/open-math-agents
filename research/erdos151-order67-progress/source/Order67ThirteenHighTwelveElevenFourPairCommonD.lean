import Order67ThirteenHighTwelveElevenFourPairSaturated

/-! Two (11,4) hubs share a (10,6) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_pair_has_common_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) :
    ∃ x ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H),
      bareDegree G x = 10 ∧ spokes G H x = 6 := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  let D := U.filter (fun x => spokes G H x = 6)
  have hSat := rank_twelve_eleven_four_pair_row_saturated c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4
  change C.card = 5 ∧ (∑ x ∈ U, (7 - spokes G H x)) = 3 ∧
    (∀ x ∈ U, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6)) at hSat
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hDef : (∑ x ∈ U, (7 - spokes G H x)) = D.card := by
    calc
      _ = ∑ x ∈ U, (if spokes G H x = 6 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hSat.2.2 x hx with hp | hp <;> simp [hp.2]
      _ = _ := by rw [← sum_filter]; simp [D]
  have hD3 : D.card = 3 := by omega
  have hDsub : D ⊆ U := filter_subset _ _
  have hUminus : (U \ D).card = 4 := by
    have hc := card_sdiff_add_card_inter U D
    have he : U ∩ D = D := inter_eq_right.mpr hDsub
    rw [he, hD3, hU7] at hc
    omega
  by_contra hn
  have hCsub : C ⊆ U \ D := by
    intro x hx
    have hxU := (mem_inter.mp hx).1
    have hxD : x ∉ D := by
      intro hxD
      have hx6 := (mem_filter.mp hxD).2
      rcases hSat.2.2 x hxU with hp | hp
      · omega
      · exact hn ⟨ x, hx, hp.1, hp.2 ⟩
    exact mem_sdiff.mpr ⟨ hxU, hxD ⟩
  have hh := card_le_card hCsub
  omega

#print axioms rank_twelve_eleven_four_pair_has_common_d
end Erdos151.Order67
