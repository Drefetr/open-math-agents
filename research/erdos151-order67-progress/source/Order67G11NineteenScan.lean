import Order67G11BandScan
import Order67G11NineteenTablesData

/-! The order-67 child column is chosen by the actual number of highs
removed. At six losses use the column for fourteen highs. At seven or
more use the one for twelve. -/
namespace Erdos151.Order67.G11.Nineteen

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table19
  | 1 => table18
  | 2 => table17
  | 3 => table16
  | 4 => table15
  | 5 | 6 => table14
  | _ => table12

end Erdos151.Order67.G11.Nineteen
