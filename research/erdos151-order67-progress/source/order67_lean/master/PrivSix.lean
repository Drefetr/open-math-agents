import order67_lean.master.PrivSixTrace
import order67_lean.master.PrivSixModel

/-! The final six-quad check on a five-element base. The enlarged
relation is used only to rule out independent subsets involving
three anchor groups. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41

theorem noSixQuads : SixQuads.Test := by
  intro M A W I D c a z _ p
  have h : Priv.Six.Base M A W I D := ⟨c,a,z,p.sub,p.n,p.size⟩
  obtain ⟨_,_,_,w⟩ := h.assign
  exact Priv.Six.impossible (w.model h)

end Erdos151.Order67.Master
