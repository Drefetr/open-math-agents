import order67_lean.private41.Slack

namespace Erdos151.Order67
open Reduction Exterior41 Private41

-- The same completed graph and arbitrary individual witness appear on
-- both sides. No use is made of the original high count.
example {G : Host} (h4 : K4Free G) (cap : Cap G)
    (_ : ¬ Colourable (marked G)) (_ : NoSigning G) (_ : Complete G)
    (_ : 30 ≤ highCount G) (checks : Checks) :
    ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q :=
  Private41.privateGroups h4 cap checks

example {G : Host} {book : Catalogue} (h4 : K4Free G) (cap : Cap G)
    (checks : Checks)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (survival : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Starts Q → Covers book Q)
    (prices : Nonpositive book) : Inputs G book :=
  ⟨Private41.privateGroups h4 cap checks,failure,survival,prices⟩

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (n : order Q ≤ 26) (v : V) : degree Q v ≤ 12 :=
  Private41.degree12 h4 cap w h n v

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (n : order Q ≤ 26) : edges Q ≤ 124 :=
  edge124 h4 cap h w n

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (checks : Checks) (w : Witness G Q) (n : order Q ≤ 26) : edges Q ≤ 123 :=
  edge123 h4 cap h checks w n

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (test : Excludes 10 6 3 [(5,5)]) (w : Witness G Q) (n : order Q ≤ 26) :
    edges Q ≤ 123 :=
  edge123_of_noFive h4 cap h test w n

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (n : order Q ≤ 26) : edges Q ≤ 123 :=
  edge123_direct h4 cap h w n

example {G Q : Host} (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (w : Witness G Q) (n : order Q ≤ 26) (b : 123 ≤ edges Q) :
    order Q = 26 ∧ edges Q = 123 ∧ 2 * population Q 8 + 3 * population Q 11 ≤ 12 ∧
      ∀ v, degree Q v ≤ 11 :=
  boundary123 h4 cap h w n b

example {G Q F : Host} {v : V} {Y W : Set67} {j : Nat}
    (p : Packing G F (Q.adj v) Y W j) (h4 : K4Free G) (cap : Cap G)
    (w : Witness G Q) (sub : ∀ y, Y y → outside Q y)
    (n : count Y = 41) (d : degree Q v = 12) (z : count W = 2) :
    count (doubleSet (Q.adj v) (bareGroup G (Q.adj v) Y)) ≤ 10 ∧
    bill G (Q.adj v) Y ≤ 22 ∧ 56 ≤ clipped G Q Y v :=
  p.twelveTwo h4 cap w sub n d z

-- At 40 take arbitrary safe anchors, with their actual exterior room.
example {G : Host} {A Y : Set67} {c : Paint} (h4 : K4Free G) (cap : Cap G)
    (n : count Y = 40) (good : Good (inherited G Y) c)
    (safe : Safe G A) (dis : ∀ x, A x → ¬ Y x) (room : ∀ x, A x → into G Y x ≤ 5) :
    ∃ W j, Packing G (comparison G Y c good) A Y W j ∧
      max (40 - (count W : Int)) (2 * (40 - (count W : Int)) - bill G A Y) ≤ clip G A Y ∧
      5 * (40 - (count W : Int)) ≤ scaled G A Y :=
  exterior40 h4 cap n good safe dis room

-- Twenty-four at (12,2) allows s = 6. Twenty-two gives exactly s = 4.
example : max (39 : Int) (2*39-24) ≤ 5*12-6 ∧
    ¬ max (39 : Int) (2*39-22) ≤ 5*12-5 ∧ max (39 : Int) (2*39-22) = 5*12-4 :=
  by decide

example : ¬ max (41 : Int) (82-13) ≤ 5*13 := by decide
example : shapeCheck [(3,3),(2,6)] 1 10 = false := ten7_missing_joint
example : shapeCheck [(3,3),(2,6),(1,10)] 1 10 = true := by decide
example : shapeCheck [(5,5)] 0 4 = true ∧ shapeCheck [(5,5)] 0 3 = false := by decide

-- Empty and complete graphs fail on a triple. Two disjoint edges pass.
example : Labelled.allowed 0 = false ∧ Labelled.allowed 63 = false ∧
    Labelled.allowed 33 = true := by decide

-- At order 26 the slope-11 price still allows 124, and slope 12 excludes it.
example : 11 * (2 * (124 : Int) - 8 * 26) ≤ 26 * 17 ∧
    ¬ 12 * (2 * (124 : Int) - 8 * 26) ≤ 26 * 18 ∧
    12 * (2 * (124 : Int) - 8 * 27) ≤ 27 * 18 := by decide

#print axioms Private41.chooseMaximum
#print axioms Private41.Pick.allowance
#print axioms Private41.Pick.family
#print axioms Private41.slot_estimates
#print axioms Private41.pack
#print axioms Private41.Family.doubleMatching
#print axioms Private41.doubles
#print axioms Private41.tenDoubles
#print axioms Private41.Packing.twelveTwo
#print axioms Private41.baseLimits
#print axioms Private41.w5
#print axioms Private41.charge
#print axioms Private41.charges
#print axioms Private41.eleven
#print axioms Private41.dense12
#print axioms Private41.noMask12
#print axioms Private41.thirteen
#print axioms Private41.nine12
#print axioms Private41.excludeTen8
#print axioms Private41.excludeThree7
#print axioms Private41.TwoQuad.excludeTwo7
#print axioms Private41.Seventeen.Base.extract
#print axioms Private41.Seventeen.Base.sharp
#print axioms Private41.Mask17.noMask17
#print axioms Private41.extractShape
#print axioms Private41.shapeLimit
#print axioms Private41.minimisePairs
#print axioms Private41.Candidate.essential
#print axioms Private41.OneQuad.excludes
#print axioms Private41.Cheap.costThree
#print axioms Private41.Cheap.excludes
#print axioms Private41.FourQuads.excludes
#print axioms Private41.SixQuads.excludes
#print axioms Private41.Packing.table
#print axioms Private41.Packing.toRow
#print axioms Private41.upperRow
#print axioms Private41.upperCaps
#print axioms Private41.degree12
#print axioms Private41.privateGroups
#print axioms Private41.exterior40
#print axioms Private41.allCaps30
#print axioms Private41.edge123
#print axioms Private41.edge124
#print axioms Private41.edge123_of_noFive
#print axioms Private41.FiveQuads.clash
#print axioms Private41.fiveQuads
#print axioms Private41.noFive
#print axioms Private41.edge123_direct
#print axioms Private41.FourQuads.Matching.separate
#print axioms Private41.FourQuads.refined
#print axioms Private41.populationBound
#print axioms Private41.boundary123
#print axioms Private41.Labelled.noDuplicates
#print axioms Private41.Labelled.census
#print axioms Private41.Labelled.coverage
#print axioms Private41.Labelled.extract
#print axioms Private41.Labelled.bound26
end Erdos151.Order67
