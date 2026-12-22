import order67_lean.master.WideCharge37
import order67_lean.master.SharpPrice37

/-! Two integer consequences of the contact estimates, rounded
separately at each high centre. The first projects the comparison
slopes using the singleton option. The second rounds link capacity. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices Conflict37

def supply (n t d : Nat) : Nat :=
  if n = 10 ∧ t = 0 ∧ d < 13 then 39 else
  if n = 10 ∧ t = 1 ∧ d < 13 then 3 else PureSide.Wide.supply n t

def projection (m k V u v a c : Int) : Int :=
  -(((u-v)*V - 2*k*a - 2*(m-k)*c)/v)

def cutG (n b t z i j : Nat) (e w : Int) : Int :=
  let p := (b:Int)-t
  let k := (n:Int)-p
  let V := 14*(n:Int)-e-22*p+2*(2*(z:Int)+i+j)
  let U := if b = 11 then
    max 900 (max (projection 55 k V 47 41 382 334) (projection 55 k V 47 37 382 298))
  else
    max 852 (max (projection 54 k V 44 40 346 314)
      (max (projection 54 k V 50 40 388 314) (projection 54 k V 50 38 388 296)))
  if t = b then 0 else (U-w+48*(b:Int)-12*p+1)/2

def cutQ (b t z i j : Nat) (lim : Int) : Int :=
  -((lim-(Conflict37.demand b t z i j:Int)+12*((b:Int)-t))/4)

end Erdos151.Order67.Master.Spend38.Sloped.Wide
