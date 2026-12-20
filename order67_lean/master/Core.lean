import order67_lean.master.Reduced

/-! Project-independent core of the order-67 master theorem. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41

/-- The original count is monotone under reduction, never assumed fixed.
The upper bound 40 is discharged before using any late local input. -/
def Local28 : Prop :=
  ∀ F : Host, Bad F → NoSigning F → Complete F → 33 ≤ highCount F →
    highCount F ≤ 40 → Review.Late F

theorem noObstruction (a : Local) (small : Endpoint25.Through25) (l : Lower)
    (late : Local28) (h33 : At33) (h34 : At34) (tail : Terminal) :
    Threshold.NoObstruction := by
  have lower := lower33 a l small
  refine Review.assemble a.early ?_ lower ?_
  · intro F k c bad n d low
    exact late F ⟨k,c,bad⟩ n d low (entry30 k c bad (by omega) (Review.data a.early k c))
  intro G F k c bad out lo hi fl
  have b : Bad F := ⟨out.1,out.2.1,out.2.2.1⟩
  have floor : WitnessCore.OrderFloor F 27 := fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w)
  have f := facts a b (by omega) floor
  have r : Reduced G F := ⟨⟨k,c,bad⟩,lower G k c bad,out,f,lo,hi,fl⟩
  by_cases eq : highCount F = 33
  · have shape := h33.transport G F r eq
    exact h33.omission G F r eq shape (fun _ w => exhaust f shape.tight w)
  by_cases next : highCount F = 34
  · exact exclude34 h34 r next
  exact excludeLater tail r (by omega)

end Erdos151.Order67.Master
