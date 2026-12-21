import order67_lean.master.Tight125
import order67_lean.master.StarSound125
import order67_lean.master.Chart125
import order67_lean.master.Chart124
import order67_lean.master.Rare125

/-! Convert catalogue coverage into the charge at every small root. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank

theorem small_of (all : ∀ g ∈ book, Valid g) {G Q : Host}
    (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 26) (x : V) (sx : support Q x) (d : degree Q x ≤ 9) :
    A - B*((degree Q x:Int)-8) ≤ neighbours Q (rate Q x) x +
      tri*(linkPairs Q x - 3*(degree Q x:Int)) := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have lo := minimum f.free w
  have top := twelve28 a f w n (by omega)
  obtain ⟨g,hg,m,hm,c,fc⟩ := cov x sx d
  obtain ⟨t,ok⟩ := all g hg m hm (paths_ok a f w n e c fc)
  apply Int.le_of_not_gt
  intro bad
  have b : neighbours Q (rate Q x) x < goal g := by
    rw [goal,c.size,c.ordered_transfer]
    omega
  refine verified c lo top b t _ _ (floor_at a f w n e d cov c fc)
    (Price124.ceiling_at lo top c) ?_ ok
  intro l u lower upper accepted
  rcases accepted with path|star|exceptional
  · exact path_safe a f w n e c fc l u lower upper path
  · exact star_safe a f w n e d c fc l u lower upper star
  exact rare_false a f w n e c u upper exceptional

end Erdos151.Order67.Master.Price125
