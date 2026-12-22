import Order67ThirteenHighTwelveElevenThreeLocalNoACross

/-! A grade-ten old high forces all four externals to be independent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_local_row_no_nine_seven_ten_spoke_forces_external_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10) :
    spokes G H s = 5 ∧ G.IsIndepSet (↑(((H \ bareRow G u).erase u) : Finset (Fin 67)) : Set (Fin 67)) ∧
      ∀ x ∈ (H \ bareRow G u).erase u, Bare G s x := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hS8 : S.card = 8 := by omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hSat := rank_twelve_eleven_three_local_row_without_nine_seven_saturates c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hsEq := hSat.2.1 s hs
  have hsCap := hSpokes s (mem_inter.mp hs).2
  have hs5 : spokes G H s = 5 := by omega
  have hs4 : bareContacts G W s = 4 := by
    have hh := hCross.1 s hs
    change bareContacts G W s = 2 * (7 - spokes G H s) at hh
    omega
  have he : W.filter (Bare G s) = W := by
    apply eq_of_subset_of_card_le (filter_subset _ W)
    change W.card ≤ bareContacts G W s
    omega
  have hAll : ∀ x ∈ W, Bare G s x := by
    intro x hx
    exact (mem_filter.mp (he.symm ▸ hx)).2
  have hInd : G.IsIndepSet W := by
    intro x hx y hy hxy hxyAdj
    have hsx := hAll x hx
    have hsy := hAll y hy
    exact hsx.2 ⟨y, hsy.1.symm, hxyAdj.symm⟩
  exact ⟨hs5, hInd, hAll⟩

#print axioms rank_twelve_eleven_three_local_row_no_nine_seven_ten_spoke_forces_external_independent
end Erdos151.Order67
