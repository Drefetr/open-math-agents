import Order67G11TwentyFourReduction
import Order67G11TwentyFourCases
import Order67G11TwentyFourColour
import Order67G11ZeroFloor
import Order67G11TideCover
import Order67G11TwentyThree

/-! The original-graph cutoff at twenty-four highs. Extend the graph
while preserving every high vertex and original bare edge before using
the sharper contact bounds. -/
namespace Erdos151.Order67
open Finset SimpleGraph G11Core
open scoped Classical

namespace G11.TwentyFour
open Generalisation12.Luna

theorem exclude67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 24) : False := by
  obtain ⟨G,h4,cap,hc,spare⟩ := exists_spare G h4 cap hc
  have floorOK := contact_lower G h4 cap spare
  have noncolour := marked_noncolourable G h4 cap hc floorOK
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨ne,bound⟩ := one_requirement Tide.all_covered G X h4 cap hc noncolour
  have hx : (Band.heavySet G).card ≤ 24 :=
    (card_le_card (Band.heavy_subset G)).trans hc.le
  have close {r : Requirement} (ok : Covered r) (req : TwentyThree.Satisfied G X r) : False := by
    obtain ⟨T,valid,neg⟩ := ok _ hx
    exact exclude G X h4 cap hc floorOK ne valid req neg
  rcases bound with ha|hb|hc'|hd|he
  · exact close coversA ha
  · exact close coversB hb
  · exact close coversC hc'
  · exact close coversD hd
  · exact close coversE he

#print axioms exclude67
end G11.TwentyFour

theorem safe_fourteen_of_at_most_twenty_four_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 24) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  rcases hc.eq_or_lt with h|h
  · by_contra miss
    have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun b => miss ⟨T,b,hT⟩)
    exact G11.TwentyFour.exclude67 G h4 cap h
  · exact safe_fourteen_of_at_most_twenty_three_high h4 (by omega)

theorem transversal_of_at_most_twenty_four_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 24) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_of_at_most_twenty_four_high h4 hc)

#check safe_fourteen_of_at_most_twenty_four_high
#check transversal_of_at_most_twenty_four_high
#print axioms safe_fourteen_of_at_most_twenty_four_high
#print axioms transversal_of_at_most_twenty_four_high
end Erdos151.Order67
