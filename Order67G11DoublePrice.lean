import Order67G11TwentyFiveRequirements

/-! Each missed heavy outsider contributes `2*(bareDegree-10)` to the
root account and is transferred to its heavy endpoint. Endpoint
multiplicities give ten units at bare degree eleven, eight at twelve,
and zero at thirteen. -/
namespace Erdos151.Order67.G11

def Frontier.debitLimit (b : Nat) := if b = 11 then 5 else if b = 12 then 2 else 0

def Frontier.endpointCharge (b : Nat) := if b = 11 then 10 else if b = 12 then 8 else 0

namespace Double

def reqSmall : TwentyFive.Requirement := ⟨13,0,39,15,12,50559,0,0,false⟩

/-- Only the price schedule of this budget is used. The checks below
apply to all degrees under the safe-set cap, without a width test. -/
def rates (K : Nat) : TwentyFive.Budget := ⟨K,21,false⟩

def maxPrice (L : Band.System) : Nat → Nat
  | 0 => (L.rates false 1 10 0).q.raw
  | t + 1 => max (L.rates false 1 10 (t+1)).q.raw (maxPrice L t)

def credit (L : Band.System) : Nat := maxPrice L 10

def saving (L : Band.System) (p : Band.Rate) (d b : Nat) : Int :=
  if d = 13 ∧ 10 ≤ b then 4*((p.q.raw : Int) - Band.heavyFee L b) else 0

def adjust (L : Band.System) (f : Bool) (d b t : Nat) : Int :=
  Int.ofNat (credit L * Frontier.endpointCharge b) - saving L (Pure.entry L f d b t) d b

def eligible (d b k t : Nat) : Prop :=
  ((11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5)) ∧
    G12.strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t

instance (d b k t : Nat) : Decidable (eligible d b k t) := by
  unfold eligible
  infer_instance

end Double
end Erdos151.Order67.G11
