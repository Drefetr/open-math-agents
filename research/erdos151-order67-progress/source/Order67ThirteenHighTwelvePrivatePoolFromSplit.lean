import Order67ThirteenHighTwelvePrivatePoolBound
import Order67ThirteenHighTwelveRegularReservoirCycles
import Order67ThirteenHighTwelveLargeGradeCuts

/-! Apply the private-fibre bound to the actual regular three-mark reservoir. -/
namespace Erdos151.Order67.Reservoir
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

variable {G : SimpleGraph (Fin 67)}
abbrev Pts := Finset (Fin 67)

theorem no_shared_seventeen (hG : G.CliqueFree 4) {H : Pts}
    (h : AfterIsolation.SharedSeventeenLows G H) : False := by
  obtain ⟨_,_,D,_,_,_,_,_,_,_,_,h17,_,hA,hS⟩ := h
  have := pool_bound (a := 4) hG hA hS
  omega

theorem no_regular_three_marks (hG : G.CliqueFree 4)
    (h : RankTwelveLargeGradeCuts G) :
    let H := (univ : Pts).filter (fun z => 6 ≤ bareDegree G z)
    let M := H.filter (fun z => ElevenHighThirteen.spokes G H z = 8)
    M.card = 3 → (∀ z ∈ H, ElevenHighThirteen.spokes G H z ≠ 8 →
      bareDegree G z = 9 ∧ ElevenHighThirteen.spokes G H z = 7) → False := by
  intro H M hm hr
  have hp := h.2.2.2.2 (show 1 ≤ M.card by omega)
  exact no_shared_seventeen hG ((hp.2.2.2.2.2 hm hr).2.2.2.1)

theorem no_regular_marks_from_split {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) → False := by
  intro H hm hRows
  have hs : AfterIsolation.RegularSplitSeventeen G H :=
    AfterIsolation.rank_twelve_original_regular_split_seventeen hG hc hn ha hm hRows
  obtain ⟨_,D,_,_,_,_,_,h17,_,hA,hS,_⟩ := hs.2
  have hb := pool_bound (a := 4) hG hA hS
  omega

#print axioms no_shared_seventeen
#print axioms no_regular_three_marks
#print axioms no_regular_marks_from_split
end Erdos151.Order67.Reservoir
