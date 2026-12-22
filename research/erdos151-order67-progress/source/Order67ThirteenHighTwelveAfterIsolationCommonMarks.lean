import Order67GraphTerminalOverlap
import Order67ThirteenHighTwelveLocalEndpoint

/-! Common marked highs use slots at lows discarded by an actual full-gain chain. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem common_mark_capacity
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H (bareRow G x))
    (hGain : e.width = (bareRow G x ∩ H).card + 2 * e.steps)
    (hxOut : x ∉ e.J) (heMarks : e.marks ⊆ e.J) (hK : G.IsIndepSet K)
    (hxK : x ∈ K) (hKMarks : e.marks ⊆ K) :
    e.marks.card ≤ e.steps + ∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2) := by
  apply ordinary_terminal_shared_low_good_le e.chain hGain
    (fun _ hl => (mem_filter.mp hl).2) hK hxK hxOut heMarks hKMarks
  intro y hy l hl hyl
  exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP (mem_filter.mp hy).2 hl hyl

#print axioms common_mark_capacity
end Erdos151.Order67.AfterIsolation
