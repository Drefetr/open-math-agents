import order67_lean.pathrank.Numbering
import order67_lean.pathrank.Bands

/-! Standalone client. Check the live interfaces and the distinction
between the arithmetic inequality and its domain. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41

variable {G : Host}

example : K4Free G → Cap G → LocalTables → Lower33.RankBound G := rankOfTables
example : K4Free G → Cap G → Certificates G → Lower33.RankBound G := rankBound
example : K4Free G → Cap G → Band G 26 28 16 → Band G 29 31 18 → Lower33.RankBound G :=
  rankOfBands

example (k : K4Free G) (cap : Cap G) (data : Certificates G)
    (bad : ¬ Colourable (marked G)) (floor27 : WitnessCore.OrderFloor G 27)
    (density : (supportSize G : Int) < 2 * Lower33.exc (Lower33.J G)) :
    18 ≤ Lower33.exc (Lower33.J G) :=
  atLeast18 k cap data bad floor27 density

example (k : K4Free G) (cap : Cap G) (data : Certificates G)
    (bad : ¬ Colourable (marked G)) (e : Lower33.exc (Lower33.J G) ≤ 18)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  skipMiddle k cap data bad e span

private def rejected (n f : Int) : Bool :=
  decide (26 ≤ n ∧ n ≤ 31 ∧ f ≤ 18 ∧ 102*f < 64*n)

example : rejected 26 16 = true := by decide +kernel
example : rejected 27 16 = true := by decide +kernel
example : rejected 28 18 = false := by decide +kernel
example : rejected 29 18 = true := by decide +kernel
example : rejected 31 18 = true := by decide +kernel
example : rejected 32 18 = false := by decide +kernel
example : (102: Int)*18 < 64*32 := by decide +kernel

/-- A real tight group from the unfiltered stream. Removing position
zero from the heavy mask makes the last listed path miss a light. -/
private def tight : Group :=
  ⟨[216,224,224,33,33,30,7,7],[25,41,49,193,38,56],[255]⟩
example : tight.accept 255 = true := by decide +kernel
example : tight.accept 254 = false := by decide +kernel
example : tight.charge 255 = 64 := by decide +kernel
example : tight.check = true := by decide +kernel

#print axioms prescribed_rank
#print axioms PathCore.price_bound
#print axioms PathCore.pivot18
#print axioms PathCore.pivot19
#print axioms checked
#print axioms Chart.accepted
#print axioms Chart.transfer
#print axioms large_net
#print axioms cancel
#print axioms endpoints
#print axioms elevenData
#print axioms noDrop
#print axioms lightCovered
#print axioms individual
#print axioms rankBound
#print axioms atLeast18
#print axioms skipMiddle
#print axioms exclude16
#print axioms exclude18
#print axioms firstBand
#print axioms secondBand
#print axioms rankOfBands
#print axioms rankOfTables

end Erdos151.Order67.PathRank
