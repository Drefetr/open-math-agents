import Lean

/-! Executable endpoint test for the all-slack energy envelope. -/
namespace Order85EnergyEnvelope

def valueAt (h g s e : Nat) : Int :=
  (h : Int)*e+max 0 (5-(s : Int)-e)*min (h : Int) ((g : Int)-(h : Int)*s)

def allows (q : Nat) (base : Int) (j g n s e : Nat) : Bool :=
  let lo := q+j
  let hi := if s = 0 then n else min n (g/s)
  let split := g/(s+1)
  [lo, hi, split, split+1].any fun h =>
    decide (lo ≤ h ∧ h ≤ hi ∧ base+8*(j : Int) ≤ valueAt h g s e)

end Order85EnergyEnvelope
