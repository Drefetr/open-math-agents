import order67_lean.master.Start124
import order67_lean.master.Accept124
import order67_lean.master.Exclude124
import order67_lean.master.Tight124
import order67_lean.master.Chart124
import order67_lean.master.Rows124Part0
import order67_lean.master.Rows124Part1
import order67_lean.master.Rows124Part2
import order67_lean.master.Rows124Part3
import order67_lean.master.Rows124Part4
import order67_lean.master.Rows124Part5
import order67_lean.master.Rows124Part6
import order67_lean.master.Rows124Part7
import order67_lean.master.Rows124Part8
import order67_lean.master.Rows124Part9
import order67_lean.master.Rows124Part10
import order67_lean.master.Rows124Part11
import order67_lean.master.Rows124Part12

/-! All eight- and nine-root intervals obey the balanced charge.
Adding the larger-root inequalities forces at least 125 edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
namespace Price124

private theorem append_valid {l r : List Group}
    (a : ∀ g ∈ l, Valid g) (b : ∀ g ∈ r, Valid g) : ∀ g ∈ l ++ r, Valid g := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem all_valid : ∀ g ∈ book, Valid g :=
  (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid cover0 cover1) cover2) cover3) cover4) cover5) cover6) cover7) cover8) cover9) cover10) cover11) cover12)

end Price124

theorem exclude124_all {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) (e : exc Q ≤ 24) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have eight := minimum f.free w
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 124 := by
    unfold exc at e
    rw [twice_edges] at e
    omega
  apply exclude124 a f w n e
  intro x sx d
  obtain ⟨g,hg,m,hm,c,fc⟩ := cov x sx d
  obtain ⟨t,ok⟩ := Price124.all_valid g hg m hm (Price124.paths_ok a f w n e c fc)
  apply Int.le_of_not_gt
  intro bad
  have b : neighbours Q (Price124.rate Q x) x < Price124.target g := by
    rw [Price124.target,c.size]
    exact bad
  refine Price124.verified c eight top d sx b t _ _ (Price124.floor_at a f w n e d cov c fc)
    (Price124.ceiling_at eight top c) ?_ ok
  intro l u lo hi accepted
  rcases accepted with ok|bad
  · exact Price124.accept_false a k w.2 n M top cov (eight x sx) c d l u lo hi
      (fun _ s => Price124.closed k w.2 d c hi s) ok
  exact Price124.path_safe a f w n e c fc l u lo hi bad

theorem floor125 {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) : 26 ≤ exc Q := by
  have e : ¬ exc Q ≤ 24 := exclude124_all a f w n
  unfold exc at *
  rw [twice_edges] at e ⊢
  omega

#print axioms floor125
end Erdos151.Order67.Master
