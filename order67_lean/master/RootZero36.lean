import order67_lean.master.Spend36
import order67_lean.master.PriceRoot33
import order67_lean.master.CutBounds

namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem exterior_of_zero (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (c : crossing G = 0) : Exterior G := by
  have pure : ∀ v, ¬ active G v → degree G v = Reduction.bareDegree G v := by
    have z := (exterior_mass f.free stop (show crossing G ≤ 7 by omega)).2.mpr c
    intro v off
    have no : ¬ support (marked G) v := by
      intro m
      have sm : count (fun y => y = v) ≤ count (exposed G) :=
        count_mono fun _ t => t.symm ▸ (show exposed G v from ⟨off,m⟩)
      rw [count_singleton] at sm
      omega
    have := mt WitnessCore.support_iff_degree_pos.mpr no
    have := degree_split G v
    omega
  obtain ⟨size,_,marks⟩ := pure_partition f.free f.cap done pure
  exact ⟨by omega,pure,c,marks⟩

end Erdos151.Order67.Master.Spend36
