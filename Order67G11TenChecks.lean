import Order67G11TenCoverage

/-! Match the lower bound on the deficit sum and the upper bounds
required by every rate schedule to the same integer. -/
namespace Erdos151.Order67.G11.Ten
open TwentyFive (reqN0 reqL0 reqE0)
open Nine (reqHit9)

structure Checks (x : Nat) : Prop where
  missA : Fits x 0 true 6 5 0 reqNoHit10
  missB : Fits x 23 true 6 4 2 reqNoHit10
  missC : Fits x 29 true 0 0 0 reqNoHit10
  hitA : Fits x 0 true 6 6 1 reqHit9
  hitB : Fits x 20 true 6 5 1 reqHit9
  hitC : Fits x 23 true 6 4 2 reqHit9
  hitD : Fits x 29 true 0 0 0 reqHit9
  manyA : Fits x 0 true 6 6 1 reqMany10
  manyB : Fits x 20 true 6 5 1 reqMany10
  manyC : Fits x 23 true 6 4 2 reqMany10
  manyD : Fits x 29 true 0 0 0 reqMany10
  narrowA : Fits x 0 false 6 6 1 reqNarrow10
  narrowB : Fits x 20 false 6 5 1 reqNarrow10
  narrowC : Fits x 23 false 6 4 2 reqNarrow10
  narrowD : Fits x 29 false 4 0 0 reqNarrow10
  narrowE : Fits x 35 false 0 0 0 reqNarrow10
  wideA : Fits x 0 false 6 6 1 reqWide10
  wideB : Fits x 20 false 6 5 1 reqWide10
  wideC : Fits x 23 false 6 4 2 reqWide10
  wideD : Fits x 29 false 0 0 0 reqWide10
  nextA : Fits x 0 false 6 5 1 reqN0
  nextB : Fits x 23 false 6 4 2 reqN0
  nextC : Fits x 29 false 0 0 0 reqN0
  lastA : Fits x 0 false 6 0 0 reqL0
  lastB : Fits x 23 false 0 0 0 reqL0
  energyA : Fits x 0 false 0 0 0 reqE0
  earlyA : ColourFits x 0 6 6 0 true
  earlyB : ColourFits x 20 6 5 1 true
  earlyC : ColourFits x 23 6 5 0 true
  earlyD : ColourFits x 24 6 4 2 true
  earlyE : ColourFits x 29 0 0 0 true
  lateA : ColourFits x 0 6 5 0 false
  lateB : ColourFits x 23 6 4 2 false
  lateC : ColourFits x 29 0 0 0 false

structure Whole (x Z : Nat) : Prop where
  miss : Covered x Z true reqNoHit10
  hit : Covered x Z true reqHit9
  many : Covered x Z true reqMany10
  narrow : Covered x Z false reqNarrow10
  wide : Covered x Z false reqWide10
  next : Covered x Z false reqN0
  last : Covered x Z false reqL0
  energy : Covered x Z false reqE0
  early : ColourCovered x Z true
  late : ColourCovered x Z false

set_option maxHeartbeats 1000000 in
theorem Checks.cover {x : Nat} (P : Checks x) (Z : Nat) : Whole x Z := by
  constructor
  · by_cases h0 : Z < 23
    · apply P.missA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.missB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.missC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.hitA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.hitB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.hitC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.hitD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.manyA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.manyB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.manyC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.manyD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.narrowA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.narrowB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.narrowC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h3 : Z < 35
    · apply P.narrowD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.narrowE.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.wideA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.wideB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.wideC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.wideD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.nextA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.nextB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.nextC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.lastA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.lastB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · apply P.energyA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.earlyA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.earlyB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 24
    · apply P.earlyC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h3 : Z < 29
    · apply P.earlyD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.earlyE.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.lateA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.lateB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.lateC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega

#print axioms Checks.cover
end Erdos151.Order67.G11.Ten
