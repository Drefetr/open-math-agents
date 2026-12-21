import order67_lean.master.AnchorPair36
import order67_lean.master.ContactPair36

/-! Every saturated occurrence at the same zero outsider uses the same
two high contacts. The pair bound therefore applies to all occurrences
together, regardless of the number of zeros at the twelve. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

theorem saturated_occupancy (f : Facts G) (done : Complete G) (stop : NoSigning G)
    (part : Exterior G) (v : V) :
    count (fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
      highBare G v + count (double35 G x) + noContact G x = 12) ≤ 2 := by
  let S := fun x => Reduction.bareDegree G x = 12 ∧ Pure.zeros G x v ∧
    highBare G v + count (double35 G x) + noContact G x = 12
  change count S ≤ 2
  by_cases nonempty : ∃ x, S x
  · obtain ⟨x,hx,hv,sat⟩ := nonempty
    obtain ⟨d,a,b,u,_⟩ := saturated_pair f done part hx hv sat
    apply Nat.le_trans _ (HighContacts.atMostTwo f part d u.diff)
    apply count_mono
    rintro y ⟨hy,vy,ey⟩
    obtain ⟨_,c,e,w,yc,ye,cap⟩ := saturated_pair f done part hy vy ey
    have hp : HighContacts.pair G v y c e :=
      ⟨by unfold high; omega,fun t => vy.2.1 (G.symm t),w.left.1,w.right.1,yc,ye,cap⟩
    rcases u.unique w f stop part with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp
    exact HighContacts.swap hp
  rw [count_empty (fun i hi => nonempty ⟨i,hi⟩)]
  decide

end Erdos151.Order67.Master.Spend36
#print axioms Erdos151.Order67.Master.Spend36.saturated_occupancy
