import Order67PEmptyFiveMissedTerminal

/-! The first exact terminal forced by a bare mixed edge at five hubs. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical

/-- A bare edge from an eight-spoke hub to a non-eight-spoke high cannot
terminate at eleven. It forces a local twelve-set retaining the mixed endpoint,
five low spokes, and exactly four of the five eight-spoke highs. -/
theorem noP_five_bare_mixed_edge_twelve_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hpNot8 : spokes G H p ≠ 8) (hEdge : Bare G u p) :
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧
      bareContacts G (J \ H) u = 5 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter fun y => spokes G H y = 8 then 1 else 0))) ≤ 1 := by
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj p x := by
    intro x hx hpx
    have hux := (mem_filter.mp hx).2.1
    exact hEdge.2 ⟨x, hux.symm, hpx.symm⟩
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hShape⟩ :=
    noP_five_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hp hMiss
  rcases hShape with hEleven | hTwelve
  · exact False.elim (hEleven.2.2.2.2 hEdge)
  · exact ⟨J, hJ, hLocal, hpJ, huNotJ, hTwelve.1, hTwelve.2.1,
      hTwelve.2.2.1, hTwelve.2.2.2.1, hTwelve.2.2.2.2⟩

#print axioms noP_five_bare_mixed_edge_twelve_terminal

end Erdos151.Order67.ThirteenHighThirteen
