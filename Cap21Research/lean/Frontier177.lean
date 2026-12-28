import FrontierGraph
import FrontierDual
import Sorted177

/-! Closure of (support, preliminary deletions, peak) = (94,35,-20).
    The graph proof uses independent terminal degrees at inactive hosts.
    The profile result keeps the original definition of jointSorted. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

theorem frontierCell177 {G : SimpleGraph (Fin 177)} {T : Finset (Fin 177)} {z : Fin 177}
    {D : Fin 177 → Finset (Fin 177)} {p a U : ℤ}
    (h4 : G.CliqueFree 4) (cap : graphCap G 21) (sz : supportSize G = 94)
    (s : Series 21 20 16 G T z D univ 35 p)
    (L : Ledger 21 20 16 G (T.erase z) 35 p a U)
    (low : ∀ y ∈ liveSet G T, 20 ≤ adaptiveScore 21 G T y)
    (pre : ∀ y ∈ univ \ T, -20 ≤ peakAt 21 G D y) : False := by
  obtain ⟨c,good⟩ := L.good
  refine Frontier.exclude Frontier.certified s L h4 cap good sz (by simpa using low) pre ?_
  rw [peakAt,s.last.2.2.2.2]
  exact neg_le_neg (low z (mem_filter.mpr ⟨s.last.2.1.mem,s.last.2.1⟩))

theorem frontierSorted177 {b : Layers.Branch} {f : Fork.Support} {h a X Z : ℕ}
    {D : ℤ} {L : Profile} {U : Entries} {sharp : Bool}
    (joint : jointSorted b f h a X Z 177 D L U sharp) : ¬ Frontier.frontiers L U := by
  have eight := joint.1.1.1
  have excess : jointExcess 177 D L U sharp := eight.1.1.1.1.1.1.1.1.1.1.1
  exact Frontier.noProfile eight.live excess.2

theorem frontierCensus177 (sharp : Bool) :
    sortedTable.length = 444 ∧
    ∀ p ∈ sortedTable, ¬ ∃ h a Z D L U,
      jointSorted p.1.2 p.1.1 h a p.2 Z 177 D L U sharp ∧ Frontier.frontiers L U := by
  refine ⟨(sortedCensus177 sharp).2.1,?_⟩
  rintro _ _ ⟨_,_,_,_,_,_,joint,paid⟩
  exact frontierSorted177 joint paid

#print axioms frontierCell177
#print axioms frontierSorted177
#print axioms frontierCensus177
end Erdos151.Cap21.Paired
