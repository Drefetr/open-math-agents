import order67_lean.review.Order67Review
open Erdos151.Order67 Erdos151.Order67.Reduction Erdos151.Order67.Exterior41
example {G : Host} (k : K4Free G) (c : Cap G) (a : Review.Early)
    (h : 30 ≤ highCount G) : WitnessCore.OrderFloor G 27 := Review.original27 a k c h
example {G : Host} (a : Review.Early) (b : Review.Late G) (k : K4Free G) (c : Cap G)
    (d : Complete G) (h : 33 ≤ highCount G) : WitnessCore.OrderFloor G 28 := by
  obtain ⟨⟨_,data⟩,fl,ha,hi⟩ := Review.inputs a b k c
  exact fun Q w => order28 k c d h data fl ha hi w
#print axioms Review.assemble
#print axioms Review.small32
