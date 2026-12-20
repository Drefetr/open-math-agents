import order67_lean.master.Reduced

/-! Project-independent core of the order-67 master theorem. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41

/-- The original count is monotone under reduction, never assumed fixed.
The upper bound 40 is discharged before using any late local input. -/
def Local28 : Prop :=
  ∀ F : Host, Bad F → NoSigning F → Complete F → 33 ≤ highCount F →
    highCount F ≤ 40 → Review.Late F

theorem dispatch {G F : Host} (r : Reduced G F) (h33 : At33) (h34 : At34)
    (tail : Terminal) : False := by
  have lo := r.low
  by_cases eq : highCount F = 33
  · have shape := h33.transport G F r eq
    exact h33.omission G F r eq shape (fun _ w => exhaust r.facts shape.tight w)
  by_cases next : highCount F = 34
  · exact exclude34 h34 r next
  exact excludeLater tail r (by omega)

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
  exact dispatch r h33 h34 tail

/-- A direct endpoint on completed noncolourable graphs suffices. -/
def ReducedEndpoint : Prop :=
  ∀ F : Host, Bad F → NoSigning F → Complete F → highCount F ≤ 25 → False

/-- Apply the count argument after reduction. A completed graph with no
admissible signing is its own predecessor by the two empty reduction paths.
This does not assert that the original host had the same high count. -/
theorem coreReduced (a : Local) (small : ReducedEndpoint) (l : Lower)
    (late : Local28) (h33 : At33) (h34 : At34) (tail : Terminal) :
    Threshold.NoObstruction := by
  rintro ⟨_,F,_,_,_,k,c,b,_,_,_,_,_,_,_,stop,done,deg,_⟩
  have h : Bad F := ⟨k,c,b⟩
  have lo : 33 ≤ highCount F := by
    have start : 26 ≤ highCount F := Nat.lt_of_not_ge (small F h stop done)
    have closed : HighCompletion.HighClosed F :=
      HighCompletion.highClosed_iff.mpr (fun x y _ _ => done x y)
    exact Nat.lt_of_not_ge fun u => fixed a l ⟨h,closed,start,u⟩
  have mid := entry30 k c b (by omega) (Review.data a.early k c)
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := Review.inputs a.early (late F h stop done lo mid) k c
  have hi := high39 k c done b lo data floor hall hist
  have fl : WitnessCore.OrderFloor F 28 := fun _ w => order28 k c done lo data floor hall hist w
  have f := facts a h (by omega) (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ident : Threshold.Output F F := ⟨k,c,b,fun _ _ e => e,fun _ => Nat.le_refl _,
    fun _ => id,Nat.le_refl _,fun _ _ e => e,fun _ => id,fun _ => Iff.rfl,
    stop,done,deg,F,.start,stop,.start⟩
  exact dispatch (G := F) (F := F) ⟨h,lo,ident,f,lo,hi,fl⟩ h33 h34 tail

end Erdos151.Order67.Master
