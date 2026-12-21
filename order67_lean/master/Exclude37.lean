import order67_lean.master.Crossing37
import order67_lean.master.Wide37Single
import order67_lean.master.Wide37Exclude
import order67_lean.master.PureExclude37
import order67_lean.master.H37B24
import order67_lean.master.PureTight37
import order67_lean.master.EndSharp37

/-! The three crossing alternatives at 37 highs are all impossible. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41

theorem exclude37 {G : Host} (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 37) : False := by
  rcases crossing37 a l f stop done h fl with ⟨p,lo,hi,ub⟩|⟨hi,sz,mx,debit⟩|⟨hi,many,lo,n⟩
  · obtain ⟨eq,lb,hb⟩ := Spend37.pure24 a l f stop done h fl p lo hi ub
    have base := Conflict37.b24 a l f p stop done h fl eq
    have dt := Spend37.tight24_of_bound a l f stop done h fl p eq ub base lb hb
    exact Spend37.saturated37 a l f stop done h fl p eq dt base lb hb
  · exact exclude_single37 a l f stop done h fl hi sz mx debit
  exact exclude_many37 a l f stop done h fl hi many lo n

end Erdos151.Order67.Master
