import Order67ResidualSixteenCaseBatch41eb888c7da5f8da
import Order67ResidualSixteenCaseBatch4c2614202ecf44fb
import Order67ResidualSixteenCaseBatch95b41477b3f184c0
import Order67ResidualSixteenCaseBatcha6869186a1c683a9
import Order67ResidualSixteenCaseBatchcb608d439f3275a1
import Order67ResidualSixteenCaseBatchceaa9f65d7d57615
import Order67ResidualSixteenCaseBatchd68ef4f9b993933f
import Order67ResidualSixteenCaseBatchdfffa328426ae4a2
import Order67ResidualSixteenS211N46Cached
import Order67ResidualSixteenS215N40Cached
import Order67ResidualSixteenS243N57Cached
import Order67ResidualSixteenS243N70Cached
import Order67ResidualSixteenS243N88Cached

/-! Assemble all checked minimum-degree cut cases at order sixteen. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SimpleGraph

theorem residual_sixteen_cut_exclusion : ResidualSixteenCutExclusion := by
  intro iS iN hS hN masks model
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hS with hs | hs | hs <;> rcases hN with hn | hn | hn | hn | hn | hn | hn | hn | hn
  all_goals rw [hs, hn] at model
  · exact Order67ResidualSixteenS211N40CachedExcluded model
  · exact Order67ResidualSixteenS211N46CachedExcluded model
  · exact Order67ResidualSixteenS211N55CachedExcluded model
  · exact Order67ResidualSixteenS211N56CachedExcluded model
  · exact Order67ResidualSixteenS211N57CachedExcluded model
  · exact Order67ResidualSixteenS211N63CachedExcluded model
  · exact Order67ResidualSixteenS211N70CachedExcluded model
  · exact Order67ResidualSixteenS211N76CachedExcluded model
  · exact Order67ResidualSixteenS211N88CachedExcluded model
  · exact Order67ResidualSixteenS215N40CachedExcluded model
  · exact Order67ResidualSixteenS215N46CachedExcluded model
  · exact Order67ResidualSixteenS215N55CachedExcluded model
  · exact Order67ResidualSixteenS215N56CachedExcluded model
  · exact Order67ResidualSixteenS215N57CachedExcluded model
  · exact Order67ResidualSixteenS215N63CachedExcluded model
  · exact Order67ResidualSixteenS215N70CachedExcluded model
  · exact Order67ResidualSixteenS215N76CachedExcluded model
  · exact Order67ResidualSixteenS215N88CachedExcluded model
  · exact Order67ResidualSixteenS243N40CachedExcluded model
  · exact Order67ResidualSixteenS243N46CachedExcluded model
  · exact Order67ResidualSixteenS243N55CachedExcluded model
  · exact Order67ResidualSixteenS243N56CachedExcluded model
  · exact Order67ResidualSixteenS243N57CachedExcluded model
  · exact Order67ResidualSixteenS243N63CachedExcluded model
  · exact Order67ResidualSixteenS243N70CachedExcluded model
  · exact Order67ResidualSixteenS243N76CachedExcluded model
  · exact Order67ResidualSixteenS243N88CachedExcluded model

theorem residual_sixteen_edges_ge_60 {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 60 ≤ G.edgeFinset.card :=
  residual_sixteen_edges_ge_60_of_checked_cuts hG hGc residual_sixteen_cut_exclusion

end Erdos151.Order67

#print axioms Erdos151.Order67.residual_sixteen_edges_ge_60
