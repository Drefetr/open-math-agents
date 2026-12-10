import Order67PEmptyFiveNoMixedCone
import Order67PEmptyFiveElevenTerminalType

/-! In the absence of mixed bare edges, every high sees every eight-spoke row. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_five_no_mixed_hub_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v) :
    (∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      ∃ x ∈ (lows H).filter (Bare G u), G.Adj v x) ∧
    (∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) := by
  have hMeet (u : Fin 67) (hu : u ∈ H) (hu8 : spokes G H u = 8)
      (v : Fin 67) (hv : v ∈ H) : ∃ x ∈ (lows H).filter (Bare G u), G.Adj v x := by
    by_contra! hn
    obtain ⟨J,hJ,hLocal,_,huJ,h | h⟩ :=
      noP_five_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hn
    · obtain ⟨hn,ht,hr,hB,_⟩ := h
      obtain ⟨x,hx,hx10,hx7⟩ := noP_five_eleven_terminal_uses_ten_seven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 huJ hJ hLocal hn ht hr hB
      exact noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
        (mem_inter.mp hx).2 hx7 hx10
    · obtain ⟨_,ht,_,hk,hBudget⟩ := h
      exact noP_five_no_mixed_no_twelve_cone hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hNoMixed hu hu8 ht hk hBudget
  refine ⟨hMeet,?_⟩
  intro u hu hu8 v hv huv
  obtain ⟨x,hx,hvx⟩ := hMeet u hu hu8 v hv
  exact (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩

#print axioms noP_five_no_mixed_hub_isolation
end Erdos151.Order67.ThirteenHighThirteen