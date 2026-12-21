import order67_lean.master.Accept128
import order67_lean.master.Exclude128
import order67_lean.master.Tight128
import order67_lean.master.Chart128
import order67_lean.master.Rows128Part0
import order67_lean.master.Rows128Part1
import order67_lean.master.Rows128Part2
import order67_lean.master.Rows128Part3
import order67_lean.master.Rows128Part4
import order67_lean.master.Rows128Part5
import order67_lean.master.Rows128Part6
import order67_lean.master.Rows128Part7
import order67_lean.master.Rows128Part8
import order67_lean.master.Rows128Part9
import order67_lean.master.Rows128Part10
import order67_lean.master.Rows128Part11
import order67_lean.master.Rows128Part12

/-! All eight- and nine-root intervals obey the balanced charge.
Adding the larger-root inequalities forces at least 129 edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
namespace Price128

private theorem append_valid {l r : List Group}
    (a : ∀ g ∈ l, Valid g) (b : ∀ g ∈ r, Valid g) : ∀ g ∈ l ++ r, Valid g := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem all_valid : ∀ g ∈ book, Valid g :=
  (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid cover0 cover1) cover2) cover3) cover4) cover5) cover6) cover7) cover8) cover9) cover10) cover11) cover12)

end Price128

theorem exclude128_all {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) (e : exc Q ≤ 24) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have eight := minimum f.free w
  have top := twelve29 a f w n (by omega)
  have M : edges Q ≤ 128 := by
    unfold exc at e
    rw [twice_edges] at e
    omega
  apply exclude128 a f w n e
  intro x sx d
  obtain ⟨g,hg,m,hm,c,fc⟩ := cov x sx d
  obtain ⟨t,ok⟩ := Price128.all_valid g hg m hm (Price128.paths_ok a f w n e c fc)
  apply Int.le_of_not_gt
  intro bad
  have b : neighbours Q (Price128.rate Q x) x < Price128.target g := by
    rw [Price128.target,c.size]
    exact bad
  refine Price128.verified c eight top d sx b t _ _ (Price128.floor_at a f w n e d cov c fc)
    (Price128.ceiling_at eight top c) ?_ ok
  intro l u lo hi accepted
  exact Price128.accept_false a k w.2 n M top cov (eight x sx) c d l u lo hi
    (fun _ s => Price128.closed k w.2 d c hi s) accepted

theorem floor129 {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) : 26 ≤ exc Q := by
  have e : ¬ exc Q ≤ 24 := exclude128_all a f w n
  unfold exc at *
  rw [twice_edges] at e ⊢
  omega

#print axioms floor129
end Erdos151.Order67.Master
