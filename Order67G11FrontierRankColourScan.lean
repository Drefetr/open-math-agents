import Order67G11TwentyFiveColourScan

/-! The corresponding checks for a good colouring, using the actual
number of highs, the width bound and a comparison edge floor. -/
namespace Erdos151.Order67.G11.Frontier.Rank.Colour

abbrev population (K : Nat) (T : TwentyFive.Colour.Offer) (x E s : Nat) : Int :=
  TwentyFive.Colour.population T x E s ⟨K,21,false⟩

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) : Bool :=
  TwentyFive.Colour.scan T ⟨K,21,false⟩

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) : Prop :=
  TwentyFive.Colour.Valid T ⟨K,21,false⟩

end Erdos151.Order67.G11.Frontier.Rank.Colour
