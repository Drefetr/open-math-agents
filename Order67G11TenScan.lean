import Order67G11NineScan
import Order67G11TenPairs

/-! A hit counts three units against five per vertex with at
least twelve bare neighbours. Only the row with the corresponding
upper bound on hits can use a nonzero price. -/
namespace Erdos151.Order67.G11.Ten

def reqNoHit10 : TwentyFive.Requirement := ⟨240,0,0,0,405,914670,0,0,true⟩
def reqMany10 : TwentyFive.Requirement := ⟨240,0,606,324,405,921858,0,0,false⟩
def reqNarrow10 : TwentyFive.Requirement := ⟨400,432,633,684,1092,1579248,0,0,false⟩
def reqWide10 : TwentyFive.Requirement := ⟨100,180,111,144,246,396540,0,0,false⟩

def transfer (p : Nat) (f : Bool) (d b t : Nat) : Int :=
  (p : Int) * ((if 12 ≤ b then 5 else 0) -
    (if f ∧ d = 13 ∧ b = 5 ∧ t = 3 then 3 else 0) : Int)

def active (L : Band.System) (rho : Nat) (f : Bool) (d b t : Nat) :=
  if f ∧ d = 13 then Triple.difference (Pure.entry L f d b t) rho else 0

def plan (P : Schedule) (r : TwentyFive.Requirement) (small : Bool) (p : Nat) :
    Eight.Plan where
  boost := Eight.clip P.cut126 P.cut128
  bonus := fun L rho f d b t => P.bonus L f d b t + active L rho f d b t
  tax := Nine.tax small
  pairs := fun L R rho => checkPairs L R rho P.stage P.lam4 P.lam5 P.lam6
  off := p = 0 ∨ r.target = Nine.reqHit9.target
  transfer := transfer p

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c s l h k p : Nat) :=
  Eight.test K T rho zRate (plan ⟨a,c,s,l,h,k⟩ r small p) (Seven.unrestricted r)

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c s l h k p : Nat) :=
  Eight.Passed K T rho zRate (plan ⟨a,c,s,l,h,k⟩ r small p) (Seven.unrestricted r)

abbrev population := Seven.population

end Erdos151.Order67.G11.Ten
