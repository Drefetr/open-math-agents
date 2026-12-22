import Order67G11ElevenCoverage

/-! Range coverage for the eleven-heavy certificates. -/
namespace Erdos151.Order67.G11.Eleven
open TwentyFive (reqN0 reqL0 reqE0)

structure Checks (x : Nat) : Prop where
  missA : Fits x 0 true 6 5 1 reqNoHit11
  missB : Fits x 23 true 6 4 2 reqNoHit11
  missC : Fits x 29 true 0 0 0 reqNoHit11
  hitA : Fits x 0 true 6 6 1 reqHit11
  hitB : Fits x 20 true 6 5 1 reqHit11
  hitC : Fits x 23 true 6 4 2 reqHit11
  hitD : Fits x 29 true 0 0 0 reqHit11
  manyA : Fits x 0 true 6 6 1 reqMany11
  manyB : Fits x 20 true 6 5 1 reqMany11
  manyC : Fits x 23 true 6 4 2 reqMany11
  manyD : Fits x 29 true 0 0 0 reqMany11
  directA : Fits x 0 false 6 5 1 reqDirect11
  directB : Fits x 23 false 6 4 2 reqDirect11
  directC : Fits x 29 false 4 0 0 reqDirect11
  directD : Fits x 35 false 0 0 0 reqDirect11
  earlyA : Fits x 0 false 6 6 1 reqEarly11
  earlyB : Fits x 20 false 6 5 1 reqEarly11
  earlyC : Fits x 23 false 6 4 2 reqEarly11
  earlyD : Fits x 29 false 0 0 0 reqEarly11
  lateA : Fits x 0 false 6 5 1 reqLate11
  lateB : Fits x 23 false 6 4 2 reqLate11
  lateC : Fits x 29 false 0 0 0 reqLate11
  coldA : Fits x 0 false 6 6 1 reqCold11
  coldB : Fits x 20 false 6 4 2 reqCold11
  coldC : Fits x 29 false 0 0 0 reqCold11
  nextA : Fits x 0 false 6 5 1 reqN0
  nextB : Fits x 23 false 6 4 2 reqN0
  nextC : Fits x 29 false 0 0 0 reqN0
  lastA : Fits x 0 false 6 5 1 reqL0
  lastB : Fits x 23 false 6 4 2 reqL0
  lastC : Fits x 29 false 0 0 0 reqL0
  energyA : Fits x 0 false 0 0 0 reqE0
  lowA : ColourFits x 0 6 5 1 true
  lowB : ColourFits x 23 6 4 2 true
  lowC : ColourFits x 29 0 0 0 true
  highA : ColourFits x 0 6 5 1 false
  highB : ColourFits x 23 6 4 2 false
  highC : ColourFits x 29 0 0 0 false

structure Whole (x Z : Nat) : Prop where
  miss : Covered x Z true reqNoHit11
  hit : Covered x Z true reqHit11
  many : Covered x Z true reqMany11
  direct : Covered x Z false reqDirect11
  early : Covered x Z false reqEarly11
  late : Covered x Z false reqLate11
  cold : Covered x Z false reqCold11
  next : Covered x Z false reqN0
  last : Covered x Z false reqL0
  energy : Covered x Z false reqE0
  earlyCol : ColourCovered x Z true
  lateCol : ColourCovered x Z false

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
  · by_cases h0 : Z < 23
    · apply P.directA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.directB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 35
    · apply P.directC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.directD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.earlyA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 23
    · apply P.earlyB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h2 : Z < 29
    · apply P.earlyC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.earlyD.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.lateA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.lateB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.lateC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 20
    · apply P.coldA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.coldB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.coldC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.nextA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.nextB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.nextC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.lastA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.lastB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.lastC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · apply P.energyA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.lowA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.lowB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.lowC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
  · by_cases h0 : Z < 23
    · apply P.highA.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    by_cases h1 : Z < 29
    · apply P.highB.use <;> (try simp [Allowed,Eight.Ready]) <;> omega
    apply P.highC.use <;> (try simp [Allowed,Eight.Ready]) <;> omega

end Erdos151.Order67.G11.Eleven
