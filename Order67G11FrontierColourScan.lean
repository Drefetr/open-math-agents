import Order67G11TwentyFiveColourScan

/-! The corresponding checks for a good colouring, using the actual
number of highs and a comparison edge floor. -/
namespace Erdos151.Order67.G11.Frontier.Colour

abbrev population (K : Nat) (T : TwentyFive.Colour.Offer) (x E s : Nat) : Int :=
  TwentyFive.Colour.population T x E s ⟨K,26,false⟩

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) : Bool :=
  TwentyFive.Colour.scan T ⟨K,26,false⟩

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) : Prop :=
  TwentyFive.Colour.Valid T ⟨K,26,false⟩

end Erdos151.Order67.G11.Frontier.Colour
