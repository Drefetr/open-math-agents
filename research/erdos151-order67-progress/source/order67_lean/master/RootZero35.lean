import order67_lean.master.Spend35
import order67_lean.master.PriceRoot33
import order67_lean.master.CutBounds

namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem exterior_of_zero (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (c : crossing G = 0) : Exterior G := by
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

theorem root_zero (a : Local) (l : Lower) (f : Facts G) (p : Exterior G)
    (hi : exc (J G) ≤ 24) : PurePrices.RootBound G false := by
  intro v hv
  have off : ¬ active G v := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv
  have sz := p.size
  have cost := pure_charge f (by omega) (by omega) a.paths l.nine l.ten (p.pure v off)
  simp only [minimum12,Nat.sub_zero,show 66 - degree G v - 1 = 65 - degree G v by omega] at cost
  unfold PurePrices.fee
  by_cases hit : Selection.r G v = 0
  · rw [if_pos hit] at cost ⊢
    omega
  rw [if_neg hit] at cost ⊢
  exact cost

end Erdos151.Order67.Master.Spend35
