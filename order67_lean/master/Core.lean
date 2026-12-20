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
    (r : Reduced G F) (h33 : At33) (h34 : At34)
    (tail : Terminal) : False := by
  have lo := r.low
  by_cases eq : Reduction.highCount F = 33
  · rcases reach33 r.facts stop done eq a.paths r.order28 l.nine l.ten with thin|pure
    · apply h33.thin G F r eq thin
      · apply Int.le_of_not_gt
        intro few
        have := small_cut_bounds r.facts.free r.facts.cap stop done (by omega)
        unfold remaining33 at thin
        omega
      have := crossing_identity r.facts.free
      have := full_le_debt r.facts.free r.facts.cap
      omega
    obtain ⟨tight,lower,upper⟩ := h33.transport G F r eq pure
    have level := pure.levels
    unfold quiet33 at level
    have := internal_le_debt r.facts.free r.facts.cap
    have shape : Shape33 F := ⟨pure.size,tight,pure.noCross,by omega,by omega,
      pure_floor33 r.facts.free r.facts.cap stop pure tight lower,
      pure_edges r.facts.free pure tight lower upper⟩
    have only : ∀ Q, Witness F Q → Q = J F := fun _ w => exhaust r.facts tight w
    obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp r.facts.bad
    have jw : Witness F (J F) := by rw [← only Q w]; exact w
    exact h33.omission G F r eq shape pure only
      (fun _ hx hit => pure.omit_direct r.facts tight jw a hx hit)
  by_cases next : Reduction.highCount F = 34
  · exact exclude34 l h34 r stop done next
  exact excludeLater tail r (by omega)

/-- A direct endpoint on completed noncolourable graphs suffices. -/
def ReducedEndpoint : Prop :=
  ∀ F : Host, Bad F → NoSigning F → Complete F → Reduction.highCount F ≤ 25 → False

/-- Apply the count argument after reduction. A completed graph with no
admissible signing is its own predecessor by the two empty reduction paths.
This does not assert that the original host had the same high count. -/
theorem coreReduced (a : Local) (small : ReducedEndpoint) (l : Lower)
    (late : Local28 a) (h33 : At33) (h34 : At34) (tail : Terminal) :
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
  exact dispatch (G := F) (F := F) a l stop done ⟨h,lo,ident,f,lo,hi,fl⟩ h33 h34 tail

/-- The historical endpoint remains available as a separate route. -/
theorem noObstruction (a : Local) (small : Endpoint25.Through25) (l : Lower)
    (late : Local28 a) (h33 : At33) (h34 : At34) (tail : Terminal) :
    Threshold.NoObstruction :=
  coreReduced a (fun F b _ _ => small F b.free b.cap) l late h33 h34 tail

end Erdos151.Order67.Master
