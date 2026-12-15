import Order67G11TwentyFiveScan
import Order67G11TwentyFiveRequirements

/-! Check a noncolourable certificate at the specified number of highs.
The numerical bound and the local checks use the same count. -/
namespace Erdos151.Order67.G11.Frontier

abbrev population (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) (x : Nat) : Int :=
  TwentyFive.population T r x ⟨K,26,false⟩

abbrev scan (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) : Bool :=
  TwentyFive.scan T r ⟨K,26,false⟩

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) : Prop :=
  TwentyFive.Valid T r ⟨K,26,false⟩

end Erdos151.Order67.G11.Frontier
