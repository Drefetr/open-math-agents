import order67_lean.master.LargeStar128
import order67_lean.master.Thirteen29
import order67_lean.master.Fee128

/-! Balance the charges on both orientations of every edge.
Ten-centres need the stronger two-heavy conclusion in the boundary
case. At eleven and twelve the bare count of two is sufficient. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open Price20 (heavy)
open scoped Classical
variable {G Q : Host} {x : V}

namespace Price128

private theorem lower (p h : Int)
    (line : ∀ i, Q.adj x i → p + keep (heavy Q x i) h ≤ rate Q x i) :
    (degree Q x:Int)*p + (count (heavy Q x):Int)*h ≤ neighbours Q (rate Q x) x := by
  unfold degree neighbours
  rw [← total_keep,← total_keep,← total_add]
  apply total_le
  intro i
  by_cases xi : Q.adj x i
  · simpa only [keep,if_pos xi] using line i xi
  simp [keep,heavy,xi]

theorem large (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (top : ∀ i, degree Q i ≤ 12) (d : 10 ≤ degree Q x) :
    54 - 65*((degree Q x:Int)-8) ≤ neighbours Q (rate Q x) x := by
  obtain ⟨h,two⟩ := large_star128 a k m M top d
  have high := top x
  rcases (show degree Q x = 10 ∨ degree Q x = 11 ∨ degree Q x = 12 by omega) with dx|dx|dx
  · by_cases eq : count (heavy Q x) = 2
    · have hit := two eq
      have line : ∀ i, Q.adj x i → -10 + keep (heavy Q x i) 12 ≤ rate Q x i := by
        intro i xi
        have hi := top i
        have pos : degree Q i ≠ 8 → 11 ≤ degree Q i := fun n => hit i ⟨xi,n⟩
        simp [rate,bill,dx,keep,heavy,xi]
        (repeat' split) <;> omega
      have := lower _ _ line
      omega
    have line : ∀ i, Q.adj x i → -10 + keep (heavy Q x i) 8 ≤ rate Q x i := by
      intro i xi
      simp [rate,bill,dx,keep,heavy,xi]
      (repeat' split) <;> omega
    have := lower _ _ line
    omega
  · have line : ∀ i, Q.adj x i → -13 + keep (heavy Q x i) 1 ≤ rate Q x i := by
      intro i xi
      simp [rate,bill,dx,keep,heavy,xi]
      (repeat' split) <;> omega
    have := lower _ _ line
    omega
  have line : ∀ i, Q.adj x i → -18 + keep (heavy Q x i) 5 ≤ rate Q x i := by
    intro i xi
    simp [rate,bill,dx,keep,heavy,xi]
    (repeat' split) <;> omega
  have := lower _ _ line
  omega

private theorem swap (Q : Host) (x y : V) : rate Q x y + rate Q y x = 0 := by
  unfold rate
  rw [joint_swap Q y x,joint_swap Q y x]
  unfold bill
  (repeat' split) <;> omega

theorem cancel (Q : Host) : total (fun x => neighbours Q (rate Q x) x) = 0 := by
  let t (x y : V) := keep (Q.adj x y) (rate Q x y)
  have zero : total (fun x => total (t x)) + total (fun y => total fun x => t x y) = 0 := by
    rw [← total_add,← total_zero]
    apply total_congr
    intro v
    rw [← total_add,← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simpa [t,keep,e,Q.symm e] using swap Q v w
    have n : ¬ Q.adj w v := fun f => e (Q.symm f)
    simp [t,keep,e,n]
  rw [← transpose t] at zero
  change total (fun x => total (t x)) = 0
  omega

end Price128

theorem exclude128 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 29) (e : exc Q ≤ 24)
    (small : ∀ x, support Q x → degree Q x ≤ 9 →
      54 - 65*((degree Q x : Int)-8) ≤ neighbours Q (Price128.rate Q x) x) : False := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have top := twelve29 a f w n (by omega)
  have M : edges Q ≤ 128 := by
    unfold exc at e
    rw [twice_edges] at e
    omega
  have localBound (x : V) : keep (support Q x) 54 - 65*weight Q x ≤
      neighbours Q (Price128.rate Q x) x := by
    by_cases sx : support Q x
    · rw [weight,keep,if_pos sx,keep,if_pos sx]
      by_cases d : degree Q x ≤ 9
      · simpa using small x sx d
      simpa using Price128.large a k w.2 M top (x := x) (by omega)
    have no (y) : ¬ Q.adj x y := fun b => sx ⟨y,b⟩
    simp [keep,sx,weight,isolated sx,neighbours,no]
  have sum := total_le localBound
  rw [total_sub,total_keep,total_mul,sum_weight,Price128.cancel] at sum
  change (order Q : Int)*54 - 65*exc Q ≤ 0 at sum
  omega

#print axioms exclude128
end Erdos151.Order67.Master
