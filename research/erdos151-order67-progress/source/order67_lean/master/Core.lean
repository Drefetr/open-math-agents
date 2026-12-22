import order67_lean.master.Exclude39
import order67_lean.master.Exclude38
import order67_lean.master.Exclude37
import order67_lean.master.Exclude36
import order67_lean.master.Exclude35
import order67_lean.master.Exclude33
import order67_lean.master.LateRegionTests
import order67_lean.master.LateLedger
import order67_lean.master.Reduced

/-! Project-independent core of the order-67 master theorem. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

/-- Joint link scores and catalogue coverage for the order-27 exclusion. -/
structure Local28 (a : Local) : Prop where
  ledger : CheckLedger a.early
  census : Region14.FourteenCensus
  pairs : Region14.PairCensus

theorem dispatch {G F : Host} (a : Local) (l : Lower) (stop : NoSigning F) (done : Complete F)
    (r : Reduced G F) : False := by
  have lo := r.low
  by_cases eq : Reduction.highCount F = 33
  · exact exclude33 a l r.facts stop done r.order28 eq
  by_cases next : Reduction.highCount F = 34
  · exact exclude34 a l r.facts stop done r.order28 next
  by_cases eq35 : Reduction.highCount F = 35
  · exact exclude35 a l r.facts stop done r.order28 eq35
  by_cases eq36 : Reduction.highCount F = 36
  · exact exclude36 a l r.facts stop done r.order28 eq36
  by_cases eq37 : Reduction.highCount F = 37
  · exact exclude37 a l r.facts stop done r.order28 eq37
  by_cases eq38 : Reduction.highCount F = 38
  · exact exclude38 a l r.facts stop done r.order28 eq38
  have hi := r.high
  exact exclude39 a l r.facts stop done r.order28 (by omega)

/-- A direct endpoint on completed noncolourable graphs suffices. -/
def ReducedEndpoint : Prop :=
  ∀ F : Host, Bad F → NoSigning F → Complete F → Reduction.highCount F ≤ 25 → False

/-- Apply the count argument after reduction. A completed graph with no
admissible signing is its own predecessor by the two empty reduction paths.
This does not assert that the original host had the same high count. -/
theorem coreReduced (a : Local) (small : ReducedEndpoint) (l : Lower)
    (late : Local28 a) :
    Threshold.NoObstruction := by
  rintro ⟨_,F,_,_,_,k,c,b,_,_,_,_,_,_,_,stop,done,deg,_⟩
  have h : Bad F := ⟨k,c,b⟩
  have lo := lower33 a l h stop done (Nat.lt_of_not_ge (small F h stop done))
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs F) k c
  have hi := high39 k c done b lo data floor hall hist
  have fl : WitnessCore.OrderFloor F 28 := fun _ w => order28 k c done lo data floor hall hist w
  have f := facts a h (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ident : Threshold.Output F F := ⟨k,c,b,fun _ _ e => e,fun _ => Nat.le_refl _,
    fun _ => id,Nat.le_refl _,fun _ _ e => e,fun _ => id,fun _ => Iff.rfl,
    stop,done,deg,F,.start,stop,.start⟩
  exact dispatch (G := F) (F := F) a l stop done ⟨h,lo,ident,f,lo,hi,fl⟩

/-- The historical endpoint remains available as a separate route. -/
theorem noObstruction (a : Local) (small : Endpoint25.Through25) (l : Lower)
    (late : Local28 a) :
    Threshold.NoObstruction :=
  coreReduced a (fun F b _ _ => small F b.free b.cap) l late

end Erdos151.Order67.Master
