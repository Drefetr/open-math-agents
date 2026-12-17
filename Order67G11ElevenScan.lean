import Order67G11NineScan
import Order67G11ElevenPairs

/-! Local certificate checks for the eleven-heavy family. In addition
to the ten-heavy schedule, the cold branch carries a transfer at live
vertices of bare degree at most three, and the gain at every low
degree-thirteen root uses the stronger six-raw coefficient. -/
namespace Erdos151.Order67.G11.Eleven
open Extended (deficit)
open Eight (Plan)
open scoped Classical

def reqNoHit11 : TwentyFive.Requirement := ⟨240,0,0,0,405,914310,0,0,true⟩
def reqHit11 : TwentyFive.Requirement := ⟨240,159,879,318,0,925362,0,0,false⟩
def reqMany11 : TwentyFive.Requirement := ⟨240,159,879,318,0,925542,0,0,false⟩
def reqDirect11 : TwentyFive.Requirement := ⟨100,99,456,0,0,394329,0,0,false⟩
def reqEarly11 : TwentyFive.Requirement := ⟨100,63,228,198,264,394812,0,0,false⟩
def reqLate11 : TwentyFive.Requirement := ⟨100,171,36,240,330,398019,0,0,false⟩
def reqCold11 : TwentyFive.Requirement := ⟨100,84,24,336,246,394269,0,0,false⟩

def active (L : Band.System) (rho : Nat) (f : Bool) (d b t : Nat) : Nat :=
  if d = 13 ∧ b < 6 then Triple.difference (Pure.entry L f d b t) rho else 0

def coldCoeff (r : TwentyFive.Requirement) : Nat :=
  if r.energy = 84 ∧ r.excess = 24 ∧ r.mass = 336 then 24 else 0

def coldWeight (d b : Nat) : Nat :=
  if b ≤ 3 then min (d-b) (14-2*b) else 0

def plan (scale : Nat) (P : Schedule) (r : TwentyFive.Requirement) (small : Bool) : Plan where
  boost := Eight.clip P.cut126 P.cut128
  bonus := fun L rho f d b t => P.bonus L f d b t + active L rho f d b t
  tax := Nine.tax small
  pairs := fun L R rho => checkPairs L R rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate
  off := P.limitRate = 0 ∨ r.target = reqHit11.target
  transfer := fun f d b t =>
    if f = true then Int.ofNat (scale * coldCoeff r * coldWeight d b) else 0

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c s l h k lim : Nat) :=
  Eight.test K T rho zRate
    (plan T.scale ⟨a,c,s,l,h,k,lim⟩ r small) (Seven.unrestricted r)

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c s l h k lim : Nat) :=
  Eight.Passed K T rho zRate
    (plan T.scale ⟨a,c,s,l,h,k,lim⟩ r small) (Seven.unrestricted r)

abbrev population := Seven.population

end Erdos151.Order67.G11.Eleven
