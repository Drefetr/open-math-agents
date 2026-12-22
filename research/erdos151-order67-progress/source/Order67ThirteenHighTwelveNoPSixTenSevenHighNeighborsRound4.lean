import Order67ThirteenHighTwelveNoPSixTenSevenTerminalRetainsRound4
import Order67ThirteenHighTwelveNoPSixHighTwoMarkedNeighborsRound4

/-! A ten-seven high has one or two marked leaves and controlled remaining high bare neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_high_neighbors_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    1 ≤ (bareRow G v ∩ U).card ∧ (bareRow G v ∩ U).card ≤ 2 ∧
    (∀ x ∈ bareRow G v ∩ (H \ U), bareDegree G x = 10 ∧ 6 ≤ spokes G H x) := by
  intro U
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hS7,hK5,hKeep,hGradesU,hGradesX,hD,hContact,hRaw,hEff⟩ :=
    rank_twelve_no_p_six_ten_seven_terminal_retains_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  change (J ∩ U).card = 5 at hK5
  have hGrow := enlargement_chain_high_count (H := U) hChain
  change (J ∩ U).card + ((bareRow G v ∩ U) \ J).card ≤ (bareRow G v ∩ U).card + 2 * 2 at hGrow
  have hAtLeast : 1 ≤ (bareRow G v ∩ U).card := by omega
  have hTwo := rank_twelve_no_p_six_high_at_most_two_marked_bare_neighbors_round4 ctx hH hAlpha hP h6 hvH
  have hEq : bareRow G v ∩ U = U.filter (Bare G v) := by
    ext x
    simp [bareRow,and_comm]
  have hAtMost : (bareRow G v ∩ U).card ≤ 2 := by rw [hEq]; exact hTwo
  refine ⟨hAtLeast,hAtMost,?_⟩
  intro x hx
  have hxRow := (mem_inter.mp hx).1
  have hxH := (mem_sdiff.mp (mem_inter.mp hx).2).1
  have hxNotU := (mem_sdiff.mp (mem_inter.mp hx).2).2
  have hxJ := hKeep (mem_inter.mpr ⟨hxRow,hxH⟩)
  have hxE : x ∈ (J ∩ H) \ (J ∩ U) := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,fun hh => hxNotU (mem_inter.mp hh).2⟩
  exact hGradesX x hxE

#print axioms rank_twelve_no_p_six_ten_seven_high_neighbors_round4
end Erdos151.Order67
