import order67_lean.threshold.Residual
import order67_lean.integration.Room30

namespace Erdos151.Order67.Threshold
open Reduction Exterior41

/-- Use the supplied reduction output on its original labels. The lower bound,
local inputs and interval exclusions are separate obligations. -/
theorem combine
    (lower : ∀ G : Host, K4Free G → Cap G → ¬ Reduction.Colourable (marked G) →
      33 ≤ highCount G)
    (inputs : ∀ F : Host, K4Free F → Cap F → ¬ Reduction.Colourable (marked F) →
      NoSigning F → Complete F → 33 ≤ highCount F →
      (∃ book, Inputs F book) ∧ Floor125 F ∧ Hall27 F ∧ Histogram27 F)
    (slices : ∀ G F : Host, K4Free G → Cap G → ¬ Reduction.Colourable (marked G) →
      Output G F → 33 ≤ highCount F → highCount F ≤ 39 → WitnessCore.OrderFloor F 28 → False) :
    NoObstruction := by
  rintro ⟨G,F,h4,cap,bad,out⟩
  have saved := out
  obtain ⟨k,c,b,_,_,_,mono,_,_,_,stop,done,_⟩ := out
  have low := Nat.le_trans (lower G h4 cap bad) mono
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := inputs F k c b stop done low
  exact slices G F h4 cap bad saved low (high39 k c done b low data floor hall hist)
    (fun _ w => order28 k c done low data floor hall hist w)

end Erdos151.Order67.Threshold
