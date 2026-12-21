import order67_lean.master.SevenDrop
import order67_lean.master.BusyContacts36

/-! Counting the twelve anchor groups. The three-zero case allows at most
seven double groups. In the other cases each group spends a high contact. -/
namespace Erdos151.Order67.Master.H39
open Reduction Exterior41 LowerPrices
open scoped Classical

def debit (t : Nat) : Int :=
  4*(16+(t:Int)) - 2*((t:Int)+max ((t:Int)+4) ((min t 7:Int)+6))

def credit (b t : Nat) : Int :=
  2*((b:Int)-t)+(if b < 6 then 2*((b:Int)-t) else 0)

end Erdos151.Order67.Master.H39
