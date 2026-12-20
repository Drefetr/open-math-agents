import order67_lean.master.LinkSlack35
import order67_lean.master.Order32
import order67_lean.master.Spend35

/-! In the all-active 35-high case at excess 22 every witness
exhausts the marked graph. The total slack therefore bounds the
three vertex contributions on any triangle in the ambient graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerDensity
open scoped Classical
variable {G : Host}

theorem marked_witness35 (a : Local) (f : Facts G) (p : Spend35.Exterior G)
    (e : exc (J G) = 22) : Witness G (marked G) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have n := (f.span (by omega) Q w).trans p.size
  have b := order32_floor a f w n
  have m : order (marked G) = 32 := by rw [← p.exactMarks,orderJ f.free,p.size]
  rw [p.exactMarks] at e
  have eq : Q = marked G := by
    refine Graph.ext w.1 ?_
    intro x y xy
    apply Classical.byContradiction
    intro no
    have := pairs_lt (P := Q.adj) (R := (marked G).adj) (fun _ _ h => w.1 h) xy no
    unfold exc twice at b e
    omega
  exact eq ▸ w

theorem triangle_slack35 (a : Local) (f : Facts G) (p : Spend35.Exterior G)
    (e : exc (J G) = 22) {x y z : V} (tri : Reduction.Tri G x y z) :
    LowerDensity.slack (marked G) x + LowerDensity.slack (marked G) y +
      LowerDensity.slack (marked G) z ≤ 9208 ∧ Witness G (marked G) := by
  have w := marked_witness35 a f p e
  refine ⟨?_,w⟩
  have tests := a.density.tests (f.free.mono (marked_sub G)) w.2
  have nn (i : V) := (localSlack f.free f.cap w tests i).1
  let u := LowerDensity.slack (marked G)
  have le : Exterior41.total (fun i =>
      keep (i=x) (u x) + keep (i=y) (u y) + keep (i=z) (u z)) ≤
      Exterior41.total u := by
    apply Exterior41.total_le
    intro i
    have xy : x ≠ y := fun e => G.loopless _ (e ▸ tri.1)
    have yz : y ≠ z := fun e => G.loopless _ (e ▸ tri.2.1)
    have xz : x ≠ z := fun e => G.loopless _ (e ▸ tri.2.2)
    by_cases ix : i=x
    · simp [keep,ix,xy,xz]
    by_cases iy : i=y
    · simp [keep,iy,Ne.symm xy,yz]
    by_cases iz : i=z
    · simp [keep,iz,Ne.symm xz,Ne.symm yz]
    simpa [keep,ix,iy,iz,u] using nn i
  rw [total_add,total_add,total_keep,total_keep,total_keep,count_singleton,count_singleton,
    count_singleton] at le
  have b := slackBound w.2
  rw [← p.exactMarks,orderJ f.free,p.size,e,p.exactMarks] at b
  unfold u at le
  omega

theorem triangle_point35 (w : Witness G (marked G)) (f : Facts G) {x y z : V}
    (tri : Reduction.Tri G x y z) (hx : 10 ≤ degree (marked G) x)
    (hy : 9 ≤ degree (marked G) y) (hz : 9 ≤ degree (marked G) z) :
    488 + 1680 * ((degree (marked G) x : Int) - 8) - 185 * linkPairs (marked G) x +
      189 * degree (marked G) x + 154 ≤ LowerDensity.slack (marked G) x ∧
    488 + 1680 * ((degree (marked G) x : Int) - 8) - 118 * linkPairs (marked G) x -
      12 * degree (marked G) x + 288 ≤ LowerDensity.slack (marked G) x ∧
    488 + 1680 * ((degree (marked G) x : Int) - 8) - 52 * linkPairs (marked G) x -
      276 * degree (marked G) x + 552 ≤ LowerDensity.slack (marked G) x := by
  have xy := tri.marked_tri.1
  have xz := (marked G).symm tri.marked_tri.2.2
  have sx : support (marked G) x := ⟨_,xy⟩
  have pair : 2 ≤ count (fun i => (marked G).adj x i ∧ 9 ≤ degree (marked G) i) :=
    two_vertices (y := y) (z := z) ⟨xy,hy⟩ ⟨xz,hz⟩ (fun e => G.loopless _ (e ▸ tri.2.1))
  have := link185Heavy w f x sx hx
  have := link118Heavy w f x sx hx
  have := link52Heavy w f x sx hx
  simp only [LowerDensity.slack,weight,keep,if_pos sx]
  omega

end Erdos151.Order67.Master
