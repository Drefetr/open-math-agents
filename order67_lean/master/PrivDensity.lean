import order67_lean.master.PrivLift
import order67_lean.master.PrivReplay1
import order67_lean.master.PrivReplay2

/-! The seventeen-vertex density check. The two RUP replays use only
proved clauses and kernel evaluation. The cases with two narrow rows
share the same degree upper bound. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Private41

theorem noSeventeenMasks : Seventeen.NoMasks := by
  intro F R N m
  obtain ⟨p,q,l,r,e,mp,mq⟩ := m.missed
  have one (w : count (fun i => N i ∧ into F R i = 3) = 1)
      (h : edges (cut F R) ≤ 20) : False := by
    have b : Priv.Board F R N p q 1 := ⟨m,l,r,e,mp,mq,w,h⟩
    obtain ⟨_,_,d⟩ := b.normalize
    exact Priv.Replay1.impossible d.diagram
  have two (w : count (fun i => N i ∧ into F R i = 3) = 2)
      (h : edges (cut F R) ≤ 21) : False := by
    have b : Priv.Board F R N p q 2 := ⟨m,l,r,e,mp,mq,w,h⟩
    obtain ⟨_,_,d⟩ := b.normalize
    exact Priv.Replay2.impossible d.diagram
  have cases := m.sizes
  simp at cases
  rcases cases with ⟨a,w⟩|⟨a,w⟩|⟨a,w⟩
  · exact one w (by omega)
  · exact two w (by omega)
  · exact two w (by omega)

end Erdos151.Order67.Master
