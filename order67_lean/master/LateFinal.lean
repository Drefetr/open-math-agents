import order67_lean.master.LateJoint
import order67_lean.master.LatePass
import order67_lean.master.SmallScreen

/-! Joint checkout for the 27-vertex witness bound. The additional
row test has no ambient graph or isomorphism-coverage premise. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Floor125

namespace Joint

theorem enumeration (a : Review.Early) (p : ShortTables) (path : PathRank.Census)
    (bound : Floor125.Census true (initialOffers (candidates a.rows.matrices))) : Enumeration true :=
  ⟨_,place a.rows.census p.words path,bound⟩

end Joint

def LinkBound (a : Review.Early) : Prop := ∃ b, Joint.Audit a.rows.matrices b

theorem LinkBound.rows {a : Review.Early} (r : LinkBound a) (p : ShortTables) :
    Enumeration true := by
  obtain ⟨b,h⟩ := r
  exact Joint.enumeration a p path_census h.census

theorem chartFloor (a : Review.Early) (p : ShortTables) (r : LinkBound a) {G : Host} :
    Exterior41.Floor125 G :=
  fun k c _ h _ _ w n => jointFloor a p k c h (r.rows p) w n

theorem chartInputs (a : Review.Early) (p : ShortTables) (r : LinkBound a) {G : Host}
    (z : Weighted27.RegionCaps G) (k : K4Free G) (c : Cap G) :
    (∃ book, Inputs G book) ∧ Exterior41.Floor125 G ∧ Hall27 G ∧ Histogram27 G :=
  jointInputs a p ⟨r.rows p,z⟩ k c

end Erdos151.Order67.Master
