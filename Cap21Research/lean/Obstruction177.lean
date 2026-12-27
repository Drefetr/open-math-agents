import PairedDual
import PairedBridge
import PairedGenerator
import Seven177
import All178

/-! The strict comparison succeeds at 177. The paired price criterion
    fails at one cell, even with unrestricted survivor costs. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.Cap19 (Bounds)

theorem margin177 :
    (∀ d : ℕ, d ≤ 21 → 177*(d:ℤ)+125 ≤ 2*((d:ℤ)*d + flo20 (177-d-1))) ∧
    177*(21:ℤ)+125 = 2*((21:ℤ)*21 + flo20 (177-21-1)) := by
  have tab : ((List.range 22).all fun d =>
      decide (177*(d:ℤ)+125 ≤ 2*((d:ℤ)*d + flo20 (177-d-1)))) = true := by decide +kernel
  exact ⟨fun d hd => of_decide_eq_true (List.all_eq_true.mp tab d
    (List.mem_range.mpr (by omega))),by decide +kernel⟩

theorem obstruction177 (a : PriceCheck.Paired.Offer) (l : Bounds) :
    ¬ PriceCheck.Paired.Fits (problem 177) a 94 35 (-20) l :=
  PairedDual.obstruction sevenProfile177 a l

theorem rejects177 (d : PriceCheck.Paired.Direction) :
    PriceCheck.Paired.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => obstruction177 d.offer _ (PriceCheck.Paired.sound ok)

theorem notCovered177 : ¬ PriceCheck.Paired.Covered (problem 177) := by
  intro h
  obtain ⟨a,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact obstruction177 a l fit

theorem pairedCovered178 : PriceCheck.Paired.Covered (problem 178) :=
  transfer178 covered178

#print axioms margin177
#print axioms obstruction177
#print axioms rejects177
#print axioms notCovered177
#print axioms pairedCovered178
end Erdos151.Cap21.Paired
