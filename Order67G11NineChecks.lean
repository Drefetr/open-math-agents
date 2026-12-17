import Order67G11NineCoverage

/-! Coverage of the integer ranges for all alternatives at nine
heavy vertices. The middle band can use either of its two bounds. -/
namespace Erdos151.Order67.G11.Nine
open TwentyFive (reqM0 reqN0 reqL0 reqE0)
open Eight (ColourFits ColourCovered Ready)

structure Checks (x : Nat) : Prop where
  hitA : Fits x 0 true 6 6 true reqHit9
  missA : Fits x 0 true 6 6 true reqNoHit9
  mediumA : Fits x 0 false 6 6 true reqM0
  nextA : Fits x 0 false 6 6 true reqN0
  lastA : Fits x 0 false 6 0 false reqL0
  energyA : Fits x 0 false 0 0 false reqE0
  colourA : ColourFits x 0 6 5
  hitB : Fits x 20 true 6 5 false reqHit9
  hitC : Fits x 24 true 6 4 false reqHit9
  hitD : Fits x 29 true 4 0 false reqHit9
  hitE : Fits x 35 true 0 0 false reqHit9
  missB : Fits x 20 true 6 5 false reqNoHit9
  missC : Fits x 24 true 6 4 false reqNoHit9
  missD : Fits x 29 true 4 0 false reqNoHit9
  missE : Fits x 35 true 0 0 false reqNoHit9
  mediumB : Fits x 20 false 6 5 true reqM0
  midA : Fits x 23 false 6 5 false reqMid9
  midB : Fits x 24 false 6 4 false reqMid9
  midC : Fits x 29 false 4 0 false reqMid9
  midD : Fits x 35 false 0 0 false reqMid9
  nextB : Fits x 20 false 6 4 false reqN0
  nextC : Fits x 29 false 0 0 false reqN0
  lastB : Fits x 29 false 0 0 false reqL0
  colourB : ColourFits x 24 6 0
  colourC : ColourFits x 29 0 0

structure Whole (x Z : Nat) : Prop where
  hit : Covered x Z true reqHit9
  miss : Covered x Z true reqNoHit9
  medium : Covered x Z false reqM0 ∨ Covered x Z false reqMid9
  next : Covered x Z false reqN0
  last : Covered x Z false reqL0
  energy : Covered x Z false reqE0
  colour : ColourCovered x Z

theorem Checks.cover {x : Nat} (P : Checks x) (Z : Nat) : Whole x Z := by
  constructor
  · by_cases h0 : Z < 20
    · apply P.hitA.use <;> (try simp [Ready]) <;> omega
    by_cases h1 : Z < 24
    · apply P.hitB.use <;> (try simp [Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.hitC.use <;> (try simp [Ready]) <;> omega
    by_cases h3 : Z < 35
    · apply P.hitD.use <;> (try simp [Ready]) <;> omega
    apply P.hitE.use <;> (try simp [Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.missA.use <;> (try simp [Ready]) <;> omega
    by_cases h1 : Z < 24
    · apply P.missB.use <;> (try simp [Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.missC.use <;> (try simp [Ready]) <;> omega
    by_cases h3 : Z < 35
    · apply P.missD.use <;> (try simp [Ready]) <;> omega
    apply P.missE.use <;> (try simp [Ready]) <;> omega
  · by_cases h0 : Z < 20
    · left; apply P.mediumA.use <;> (try simp [Ready]) <;> omega
    by_cases h1 : Z < 23
    · left; apply P.mediumB.use <;> (try simp [Ready]) <;> omega
    by_cases h2 : Z < 24
    · right; apply P.midA.use <;> (try simp [Ready]) <;> omega
    by_cases h3 : Z < 29
    · right; apply P.midB.use <;> (try simp [Ready]) <;> omega
    by_cases h4 : Z < 35
    · right; apply P.midC.use <;> (try simp [Ready]) <;> omega
    right; apply P.midD.use <;> (try simp [Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.nextA.use <;> (try simp [Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.nextB.use <;> (try simp [Ready]) <;> omega
    apply P.nextC.use <;> (try simp [Ready]) <;> omega
  · by_cases h0 : Z < 29
    · apply P.lastA.use <;> (try simp [Ready]) <;> omega
    apply P.lastB.use <;> (try simp [Ready]) <;> omega
  · apply P.energyA.use <;> (try simp [Ready]) <;> omega
  · by_cases h0 : Z < 24
    · apply P.colourA.use <;> (try simp [Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.colourB.use <;> (try simp [Ready]) <;> omega
    apply P.colourC.use <;> (try simp [Ready]) <;> omega

#print axioms Checks.cover
end Erdos151.Order67.G11.Nine
