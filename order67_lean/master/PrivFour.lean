import order67_lean.master.PrivFourTrace
import order67_lean.master.PrivFourModel

/-! No simultaneous choice of four full groups over six points. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41

theorem noFourQuads : FourQuads.RefinedTest := by
  intro M A W I D c a z sub n big _ _ _
  have h : Priv.Four.Base M A W I D := ⟨c,a,z,sub,n,big⟩
  obtain ⟨_,_,_,w⟩ := h.assign
  exact Priv.Four.Trace.impossible (w.model h)

end Erdos151.Order67.Master
