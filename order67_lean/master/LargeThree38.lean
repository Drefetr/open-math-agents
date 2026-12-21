import order67_lean.master.HeavyPaint38

/-! Three heavy neighbours need at least five total units of excess.
At a ten-centre, four heavy neighbours need six units. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41
open Price20 (heavy)
variable {Q : Host} {x : V}

theorem large_three38 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (top : ∀ y, degree Q y ≤ 12) (d : 10 ≤ degree Q x) (h : count (heavy Q x) = 3) :
    5 ≤ excess Q x := by
  by_contra low
  obtain ⟨_,p⟩ := LargeStar.make_cover a k m M top d (by omega) (by omega)
  apply p.split k m (top x) (by omega) (by omega)
  rw [h]
  have := top x
  omega

theorem large_four38 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (top : ∀ y, degree Q y ≤ 12) (d : degree Q x = 10) (h : count (heavy Q x) = 4) :
    6 ≤ excess Q x := by
  by_contra low
  obtain ⟨_,p⟩ := LargeStar.make_cover (x := x) a k m M top (by omega) (by omega) (by omega)
  have size := (p.counts k m (top x) (by omega)).1
  rw [h] at size
  omega

#print axioms large_three38
#print axioms large_four38
end Erdos151.Order67.Master
