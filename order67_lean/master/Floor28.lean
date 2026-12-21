import order67_lean.master.Light28
import order67_lean.master.Failed65
import order67_lean.master.Start20
import order67_lean.master.StarRemainder20

/-! At order 28 and excess 18 every violating nine-link is also
a violating order-31 chart. Its order-31 remainder budget drops by
thirteen edges. A single failed start now suffices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank SmallStar
open scoped Classical
variable {G Q : Host}

private theorem bad28 {x : V} {g : Group} {m : Nat} (a : Local) (k : K4Free Q)
    (minQ : Minimal Q) (n : order Q = 28) (e : exc Q = 18)
    (top : ∀ i, degree Q i ≤ 10) (d : degree Q x = 9)
    (hg : g ∈ book) (hm : m ∈ g.masks) (c : Chart Q x g m)
    (acc : g.accept m = true) (bad : PriceSmall.bad 31 g m = true) : False := by
  have ok := List.all_eq_true.mp screened g hg
  have sz := c.size.trans d
  simp only [screen,sz,bne_self_eq_false,Bool.false_or,List.all_eq_true] at ok
  have t := ok m hm
  simp only [acc,Bool.not_true,Bool.false_or,Bool.and_eq_true,bad] at t
  have h := t.2
  simp only [SmallStar.test,show ¬(31 : Nat) = 30 by decide,if_false,decide_eq_true_eq] at h
  rw [counted c] at h
  have pos : ∃ y, startsAt c y := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := startsAt c) fun y hy => no ⟨y,hy⟩
    omega
  obtain ⟨_,i,startI,rfl⟩ := pos
  have fail := failed_start k minQ top d c startI
  have min65 := failed65 a k minQ (c.adj i) (top _) fail
  have b := SmallStar.budget k minQ c
  unfold exc at e
  omega

theorem floor28 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28) :
    20 ≤ exc Q := by
  have lo := f.individual Q w
  have parity := LowerDensity.even_exc Q
  by_cases e : exc Q = 18
  · apply False.elim
    refine exclude18at28 a f w n e ?_
    intro x d g hg m hm c _ acc bad
    exact bad28 a (f.free.mono (w.1.trans (marked_sub G))) w.2 n e
      (ten28 a f w n e) d hg hm c acc bad
  omega

end Erdos151.Order67.Master
