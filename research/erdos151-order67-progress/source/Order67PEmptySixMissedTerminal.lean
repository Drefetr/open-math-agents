import Order67PEmptySixInitial
import Order67PEmptyConeTerminal

/-! Six-hub cone terminals have order eleven or twelve. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_missed_high_cone_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ (J.card = 11 ∨ J.card = 12) ∧
      (J ∩ H).card + 17 ≤ 2 * J.card ∧
      17 ≤ J.card + bareContacts G (J \ H) u ∧ (J ∩ U).card ≤ 5 := by
  intro U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,hWidth,hR⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP
      hu hu8 hv hMiss
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hK : k ≤ 5 := by
    have hh : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hc := card_le_card hh
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),show U.card = 6 from hCount] at hc
    exact hc
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + 6 + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hu hu8 huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 27 + 2 * k at hm
    have hU6 : U.card = 6 := hCount
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  refine ⟨J,hJ,hLocal,hvJ,huJ,?_,hWidth,hR,hK⟩
  rcases hRank with h10 | h11 | h12 | h13
  swap
  · exact Or.inl h11
  swap
  · exact Or.inr h12
  swap
  · have hf := effective_floor_at_independent_thirteen hNo14 hJ h13
    have hm := hMark 95 hf
    change 17 ≤ J.card + r at hR
    omega
  exfalso
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h10
  have hm := hMark 63 hf
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hRet : r ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  change S.card + 17 ≤ 2 * J.card at hWidth
  change 17 ≤ J.card + r at hR
  obtain ⟨hRawSoft,hRawHard⟩ := noP_raw_upper_from_grade_bounds (J := J)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hRawSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hRawHard
  have hkCases : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  rcases hkCases with h | h | h <;> omega

#print axioms noP_six_missed_high_cone_terminal
end Erdos151.Order67.ThirteenHighThirteen
