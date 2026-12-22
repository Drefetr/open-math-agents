import order67_lean.master.SmallPrice20Rows
import order67_lean.master.Ten20

/-! At a nine, admissibility of all light labels follows by taking
the reverse edge in the accepted chart at the opposite eight. -/
namespace Erdos151.Order67.Master.PriceSmall
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private PathRank.transport from order67_lean.pathrank.SeedSlack
variable {Q : Host} {v w : V} {g : Group} {m : Nat}

noncomputable def share (Q : Host) (v w : V) : Int :=
  oriented (degree Q v == 8) (!(degree Q w == 8))
    (joint Q v w (fun _ => True)) (joint Q v w (fun z => degree Q z ≠ 8))

noncomputable def adjustment (Q : Host) (v : V) := neighbours Q (share Q v) v

private theorem share_swap (Q : Host) (v w : V) :
    share Q v w + share Q w v = 0 := by
  unfold share
  rw [joint_swap Q v w, joint_swap Q v w]
  cases degree Q v == 8 <;> cases degree Q w == 8 <;> simp [oriented]

theorem balance (Q : Host) : total (adjustment Q) = 0 := by
  let f := fun v w => keep (Q.adj v w) (share Q v w)
  have eq : total (fun v => total (f v)) + total (fun w => total (fun v => f v w)) = 0 := by
    rw [← total_add, ← total_zero]
    apply total_congr
    intro v
    rw [← total_add, ← total_zero]
    apply total_congr
    intro w
    by_cases e : Q.adj v w
    · simpa [f,keep,e,Q.symm e] using share_swap Q v w
    · have ne : ¬ Q.adj w v := fun a => e (Q.symm a)
      simp [f,keep,e,ne]
  rw [← transpose f] at eq
  change total (fun v => total (f v)) = 0
  omega

private theorem bit_eq (a : Chart Q v g m) (lo : MinEight Q) (i : Fin g.rows.length) :
    m.testBit i.val = (!(degree Q (a.f i) == 8)) := by
  have d := lo (a.f i) ⟨v,Q.symm (a.adj i)⟩
  apply Bool.eq_iff_iff.mpr
  rw [a.heavy]
  simp
  omega

private theorem transfer (a : Chart Q v g m) (lo : MinEight Q) :
    charge g m = adjustment Q v := by
  unfold adjustment charge
  rw [← PathRank.transport a]
  have eq : part g m = share Q v ∘ a.f := by
    funext i
    simp only [part,share,Function.comp_def]
    rw [a.codegree, a.commonHeavy lo, bit_eq a lo i]
    simp only [a.size]
  rw [eq]

private theorem eight_chart (hg : g ∈ book) (hm : m ∈ g.masks) (d : g.rows.length = 8)
    (acc : g.accept m = true) :
    valid g m = true ∧ 72 ≤ charge g m := by
  have ok := List.all_eq_true.mp checked g hg
  have t : g.masks.all (fun m => !g.accept m ||
      (valid g m && decide (72 ≤ charge g m))) = true := by
    simpa [check,d] using ok
  have h := List.all_eq_true.mp t m hm
  simp [acc] at h
  exact h

private theorem opposite (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q)
    (vw : Q.adj v w) (dv : degree Q v = 9) (dw : degree Q w = 8) :
    listed (joint Q v w (fun _ => True)) (joint Q v w (fun z => degree Q z ≠ 8)) = true := by
  obtain ⟨g,hg,m,hm,a,forces⟩ := cov w ⟨_,Q.symm vw⟩ (by omega)
  obtain ⟨i,hi⟩ := a.onto v (Q.symm vw)
  have good := (eight_chart hg hm (a.size.trans dw) (a.accepted (by omega) lo forces paths)).1
  unfold valid at good
  have test := List.all_eq_true.mp good i (List.mem_finRange i)
  rw [joint_swap Q v w,joint_swap Q v w]
  simp only [a.codegree,a.commonHeavy lo,bit_eq a lo i,hi] at test
  simpa [a.size,dw,dv] using test

theorem at_nine (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q)
    (a : Chart Q v g m) (dv : degree Q v = 9) : valid g m = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [a.codegree,a.commonHeavy lo,bit_eq a lo i]
  by_cases dw : degree Q (a.f i) = 8
  · simpa [a.size,dv,dw] using opposite lo cov paths (a.adj i) dv dw
  simp [a.size,dv,dw]

def rate (n : Nat) : Int := if n = 30 then 107 else 111

theorem small (lo : MinEight Q) (cov : CatalogueCover Q) (paths : LightCovered Q)
    (nine : ∀ v, degree Q v = 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true → bad (order Q) g m = true → False)
    (s : support Q v) (d : degree Q v ≤ 9) :
    72 ≤ rate (order Q) * ((degree Q v : Int) - 8) + adjustment Q v := by
  obtain ⟨g,hg,m,hm,a,forces⟩ := cov v s d
  have acc := a.accepted d lo forces paths
  rw [← transfer a lo]
  by_cases e : degree Q v = 8
  · have t := eight_chart hg hm (a.size.trans e) acc
    simp [e,t.2]
  have dv : degree Q v = 9 := by have := lo v s; omega
  have ok : ¬ bad (order Q) g m = true := nine v dv g hg m hm a forces acc
  simp only [bad,at_nine lo cov paths a dv,Bool.true_and,decide_eq_true_eq] at ok
  rw [dv]
  unfold rate
  split at ok <;> split <;> omega

end Erdos151.Order67.Master.PriceSmall
