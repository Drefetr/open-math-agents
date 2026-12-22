import order67_lean.master.PrivPairModel
import order67_lean.master.PrivPairTrace

/-! All four-mask configurations on eleven base points are excluded
using only the edge band, the base charge bounds and compatibility of
pairs. The individual cost assumptions are unnecessary here. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41

theorem noPair11 : Cheap.PairTest11 := by
  intro F A W D f _ a z lo hi _ _ shape
  obtain ⟨B,I,_,sub,zero,n,_,size,_⟩ := shape
  have quads (x) (ix : I x) : count (D x) = 4 := by
    apply size x ix
    intro bx
    have p := count_mono (S := fun y => y = x) (T := B) (fun _ e => e.symm ▸ bx)
    rw [count_singleton] at p
    omega
  have h := Priv.Pair.assemble f a z lo hi sub n quads
  obtain ⟨_,_,_,w⟩ := h.assign
  exact Priv.Pair.impossible (w.model h)

end Erdos151.Order67.Master
