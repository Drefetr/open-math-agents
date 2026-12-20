import order67_lean.master.LateFinal
import order67_lean.master.LateLimits

/-! The scoring obligation with explicit supply bounds. Each tested link
uses its own ticket vector throughout, so the finite condition does not
recurse into any other row. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Floor125 R13

def CheckLedger (a : Review.Early) : Prop :=
  ∀ n, 8 ≤ n → n ≤ 12 → ∀ L : Link n, Joint.labelled a.rows.matrices n L →
    Joint.Guard L → Joint.Checked L → ∀ B, Joint.GoodBlocks L B →
      Joint.evaluate Joint.limits15 n (Joint.enc L B)

theorem CheckLedger.bound {a : Review.Early} (h : CheckLedger a) : LinkBound a :=
  ⟨Joint.limits15.ledger, fun n lo hi L label guard checked B good =>
    Joint.verified Joint.limits15_valid (h n lo hi L label guard checked B good)⟩

theorem CheckLedger.floor {G : Host} {a : Review.Early} (h : CheckLedger a)
    (p : ShortTables) : Exterior41.Floor125 G :=
  chartFloor a p h.bound

end Erdos151.Order67.Master
