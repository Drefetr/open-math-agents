import order67_lean.master.LastWidth35
import order67_lean.master.RoundRange35

/-! The rounded neighbourhood bounds eliminate the last possible
width. The contradiction uses no hypothesis on the H35 ledger. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33

theorem exclude35 {G : Host} (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 35) : False := by
  obtain ⟨p,e,_,_,no⟩ := last_width35 a l f stop done fl h
  exact no (Spend35.rounded_range35 l f stop done h fl p e)

end Erdos151.Order67.Master
