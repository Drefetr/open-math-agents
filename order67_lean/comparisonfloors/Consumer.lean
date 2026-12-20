import order67_lean.comparisonfloors.Ranges

namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey
set_option maxRecDepth 4096

example {s top n b a c : Nat} {r : List Nat} (lim : Limit s top) (old : Valid s r)
    (ok : test s top r n b a c = true) : Floor (s+1) n b := step lim old ok

example : Floor 8 26 52 := validCore8 26
example : Floor 8 29 72 := validCore8 29
example : Floor 12 52 182 := validCore12 52
example (h : Nine) (g : Elementary) (z : Improvements) : Floor 12 57 248 := validBoost12 h g z 57
example : Floor 13 67 324 := elementary67
example (h : Nine) (g : Elementary) : Floor 13 67 335 := validWeak13 h g 67
example (h : Nine) (g : Ten) : Floor 13 67 338 := validStrong13 h g 67
example (h : Nine) (g : Ten) : Floor 12 51 178 := validStrong12 h g 51
example (h : Nine) (g : Ten) : Floor 12 58 261 := validStrong12 h g 58
example (h : Nine) (g : Ten) : Floor 11 47 170 := validStrong11 h g 47

variable {G F : Host} {P : Set67} {c : Paint}

example (h : Nine) (g : Ten) (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 66) :
    37224 + bill F P theta + 6*(count (fun x => P x ∧ into F P x = 13) : Int) ≤
      116 * edges (cut F P) := selection h g cap ok size

example (h : Nine) (g : Elementary) (cap : Cap G) (ok : ComparisonOK G P F) (size : count P = 66) :
    36943 + bill F P theta ≤ 58 * mass F P P :=
  liveWeak h g (j := 1) (by decide) (by decide) cap ok size

example (h : Nine) (g : Ten) (cap : Cap G) (good : Good (inherited G P) c)
    {x : V} (outside : ∀ y, P y → y ≠ x ∧ ¬ G.adj x y) (size : count P = 53) :
    804 ≤ 4 * edges (cut (comparison G P c good) P) := high53 h g cap good outside size

example (k : K4Free G) (floor27 : WitnessCore.OrderFloor G 27)
    (rank : Lower33.RankBound G) (density : WitnessDensity G)
    (bad : ¬ Colourable (inherited G P)) (small : count (survivors G P) ≤ 36) :
    27 ≤ count (survivors G P) ∧ 18 ≤ Lower33.exc (state G P) ∧
      (count (survivors G P) : Int) < 2 * Lower33.exc (state G P) :=
  liveGate k floor27 rank density bad small

-- Same line and parent, one extra edge. The test must reject it.
example : test 12 67 strong12 67 338 9 247 = true := by decide +kernel
example : test 12 67 strong12 67 339 9 247 = false := by decide +kernel
example : checkPay strong12 strongPay strongLines.tail = false := by decide +kernel
example : price 12 66 weak12 theta 58 1 1 564 = false := by decide +kernel

#print axioms restricted
#print axioms step
#print axioms iterate
#print axioms liftTwo
#print axioms eraseStep
#print axioms weighted
#print axioms at51
#print axioms elementary67
#print axioms validWeak12
#print axioms validWeak13
#print axioms validStrong12
#print axioms validStrong13
#print axioms terminal
#print axioms live
#print axioms liveWeak
#print axioms selection
#print axioms ordinary66
#print axioms anchored
#print axioms allHigh
#print axioms high53
#print axioms smallThree
#print axioms liftDeficit
#print axioms validBoost12
#print axioms liveBoost
#print axioms selectionBoost
#print axioms via39
#print axioms viaTwelve
#print axioms connected
#print axioms span_eq
#print axioms liveGate
#print axioms split32
#print axioms remaining32

end Erdos151.Order67.ComparisonFloors
