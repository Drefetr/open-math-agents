import order67_lean.master.Lower

/-! Three linear upper bounds on the score of a heavy vertex. An edge
to another heavy vertex has zero signed fee. On the other edges the
codegree is at least two and the fee is bounded by the corresponding
line through the codegree-two, three or four entries. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {G Q : Host}

theorem linkSlope35 (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) (s b u : Int)
    (light : ∀ p j, 2 ≤ p → p + 4 ≤ degree Q v →
      52 * (p:Int) + tenPrice p j ≤ s * p + b)
    (heavy : ∀ p : Nat, 2 ≤ p → p + 4 ≤ degree Q v →
      52 * (p:Int) + u ≤ s * p + b) :
    LowerDensity.score Q v ≤ s * linkPairs Q v + b * (degree Q v:Int) -
      u * (count (fun y => Q.adj v y ∧ 9 ≤ degree Q y) : Int) := by
  let X : Set67 := fun _ => False
  let price := fun y => keep (9 ≤ degree Q y) 1
  let p := fun y => (into Q (Q.adj v) y : Int)
  have k := f.free.mono (w.1.trans (marked_sub G))
  have bound : neighbours Q (fun y => 52 * p y + u * price y) v ≤
      neighbours Q (fun y => s * p y + b + tenSigned Q X v y) v := by
    apply neighbours_le
    intro y e
    obtain ⟨i,j,ne,vi,yi,vj,yj⟩ := w.2.two_triangles e
    have lo : 2 ≤ into Q (Q.adj v) y :=
      two_vertices (y := i) (z := j) ⟨vi,yi⟩ ⟨vj,yj⟩ ne
    have hi : into Q (Q.adj v) y + 4 ≤ degree Q v :=
      (R13.root_strong k w.2 a).codegree k e
    have dark : ¬ outsideLight Q X v := fun t => by have := t.2; omega
    by_cases big : 9 ≤ degree Q y
    · have dy : ¬ outsideLight Q X y := fun t => by have := t.2; omega
      simpa only [p,price,keep,big,if_true,tenSigned,dark,dy,if_false,Int.mul_one,
        Int.sub_zero,Int.add_zero] using heavy _ lo hi
    have dy : outsideLight Q X y := ⟨id,by
      have := minimum f.free w y ⟨_,Q.symm e⟩
      omega⟩
    have fee : 52 * p y + tenFee Q X v y ≤ s * p y + b := light _ _ lo hi
    simp only [price,keep,big,if_false,tenSigned,dark,dy,if_true,Int.mul_zero]
    omega
  have tally : neighbours Q price v = (count (fun y => Q.adj v y ∧ 9 ≤ degree Q y) : Int) := by
    rw [← indicator]
    apply total_congr
    intro y
    by_cases e : Q.adj v y <;> simp [price,keep,e]
  rw [neighbours_add,neighbours_mul,neighbours_mul,tally,neighbours_add,neighbours_add,
    neighbours_mul,neighbours_const,Int.mul_comm (degree Q v : Int) b] at bound
  unfold LowerDensity.score tenAdjustment
  rw [link_into]
  unfold p X at bound
  omega

theorem link185Heavy (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 185 * linkPairs Q v - 189 * (degree Q v : Int) -
      77 * (count (fun y => Q.adj v y ∧ 9 ≤ degree Q y) : Int) := by
  have bound := linkSlope35 w f v a h 185 (-189) 77
    (by intro p j lo _; unfold tenPrice; split <;> omega) (by intro p lo _; omega)
  omega

theorem link185 (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 185 * linkPairs Q v - 189 * (degree Q v : Int) := by
  have := link185Heavy w f v a h
  omega

theorem link118Heavy (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 118 * linkPairs Q v + 12 * (degree Q v : Int) -
      144 * (count (fun y => Q.adj v y ∧ 9 ≤ degree Q y) : Int) := by
  have bound := linkSlope35 w f v a h 118 12 144
    (by intro p j lo _; unfold tenPrice; split <;> omega) (by intro p lo _; omega)
  omega

theorem link118 (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 118 * linkPairs Q v + 12 * (degree Q v : Int) := by
  have := link118Heavy w f v a h
  omega

theorem link52Heavy (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 52 * linkPairs Q v + 276 * (degree Q v : Int) -
      276 * (count (fun y => Q.adj v y ∧ 9 ≤ degree Q y) : Int) := by
  have bound := linkSlope35 w f v a h 52 276 276
    (by intro p j lo _; unfold tenPrice; split <;> omega) (by intro p lo _; omega)
  omega

theorem link52 (w : Witness G Q) (f : Facts G) (v : V) (a : support Q v)
    (h : 10 ≤ degree Q v) :
    LowerDensity.score Q v ≤ 52 * linkPairs Q v + 276 * (degree Q v : Int) := by
  have := link52Heavy w f v a h
  omega

end Erdos151.Order67.Master
