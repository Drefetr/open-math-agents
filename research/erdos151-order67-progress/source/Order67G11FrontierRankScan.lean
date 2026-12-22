import Order67G11TwentyFiveScan
import Order67G11TwentyFiveRequirements

/-! Check a noncolourable certificate at the specified number of highs.
The sum of the degree and the bare degree is at most twenty-one. -/
namespace Erdos151.Order67.G11.Frontier.Rank

abbrev population (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) (x : Nat) : Int :=
  TwentyFive.population T r x ⟨K,21,false⟩

abbrev scan (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) : Bool :=
  TwentyFive.scan T r ⟨K,21,false⟩

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (r : TwentyFive.Requirement) : Prop :=
  TwentyFive.Valid T r ⟨K,21,false⟩

end Erdos151.Order67.G11.Frontier.Rank
