import order67_lean.master.Ten20

/-! Mixed-edge fees in the two order-thirty comparisons. -/
namespace Erdos151.Order67.Master.Price30

def fee (big : Bool) : Nat → Nat → Int
  | 2,2 => if big then 16 else 17
  | 3,0 => if big then 12 else 14
  | 3,1 => if big then 16 else 18
  | 3,2 => if big then 16 else 18
  | 3,3 => if big then 16 else 17
  | 4,4 => if big then 16 else 10
  | _,_ => 0

end Erdos151.Order67.Master.Price30
