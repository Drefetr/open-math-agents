import order67_lean.master.Lower

/-! The small pivot window already supplies the required heavy free
position at order nineteen, irrespective of the ambient degrees. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank

theorem order20at22 {G Q H : Host} {v x y z : V} (a : Local) (f : Facts G)
    (w : Witness G Q) (_n : order Q = 31) (_e : exc Q = 22) (p : PathCore Q H v x y z) :
    20 ≤ order H := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have c := p.critical k
  have tests := p.of_nine_positions k
    ((a.paths.pivots H x y z p.xy p.yz p.xz p.path.ne c).test c)
  have lo := p.order19 k tests
  by_cases sm : order H ≤ 19
  · obtain ⟨i,si,_,win⟩ :=
      path_window path_census a.paths.words c sm p.xy p.yz p.xz p.path.ne
    have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
    exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
  omega

end Erdos151.Order67.Master
