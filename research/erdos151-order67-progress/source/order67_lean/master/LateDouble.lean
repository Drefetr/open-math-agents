import order67_lean.master.LateMark
import order67_lean.master.LateCross
import order67_lean.master.LateInside

/-! Partition the alternatives at a double, then use the same alternative
a second time on edges newly double after one switch. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch

variable {Q : Host} {a b c : Choice} {x y z w : V}

def Sw (Q : Host) (a : Choice) (x y : V) :=
  On Q a y x ∧ Changed Q a (rev Q a y) x y

def Lost (Q : Host) (a : Choice) (x y : V) :=
  On Q a y x ∧ On Q a x y ∧ ¬ On Q (rev Q a y) x y

theorem Lost.before (h : Fits Q a) (l : Lost Q a x y) : Two Q a x := by
  obtain ⟨z,p⟩ := someOn (revFits h y) (x := x) ⟨y,l.2.1.1⟩
  have n : ¬ Around Q (rev Q a y) x z y := fun r => l.2.2 (On.along (revFits h y) p r)
  have u := (revUpdate h l.2.1.1).symm
  exact ⟨z,y,p.move u n,l.2.1,avoid u n⟩

theorem Lost.after (h : Fits Q a) (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a)
    (hi : degree Q x ≤ 12) (l : Lost Q a x y) : ¬ Two Q (rev Q a y) x := by
  intro t
  have f := revFits h y
  have := manyOn f k (o _ f) t
  have := size h k (o _ h) l.2.1
  have sum : count (On Q (rev Q a y) x) + count (Around Q a x y) ≤ degree Q x := by
    refine count_disjoint_le (fun _ p => p.1) (fun _ => close h l.2.1.1) ?_
    intro z p r
    have n : ¬ Around Q (rev Q a y) x z y := fun r => l.2.2 (On.along f p r)
    exact avoid (revUpdate h l.2.1.1).symm n (l.2.1.2.back r)
  omega

theorem either (h : Fits Q a) (p : On Q a x y) (q : On Q a y x)
    (n : ¬ Overlap Q a x y) : Sw Q a x y ∨ Lost Q a x y := by
  by_cases e : On Q (rev Q a y) x y
  · exact .inl ⟨q,p,e,revUpdate h p.1,fun z d t r => n ⟨e,z,d,r,t⟩⟩
  exact .inr ⟨q,p,e⟩

theorem double (h : Fits Q a) (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a)
    (p : On Q a x y) (q : On Q a y x) :
    Sw Q a x y ∨ Lost Q a x y ∨ Sw Q a y x ∨ Lost Q a y x := by
  by_cases n : Overlap Q a x y
  · exact .inr (.inr (either h q p (cross h k o p q n)))
  exact (either h p q n).imp_right Or.inl

theorem Sw.mark (h : Fits Q a) (s : Sw Q a x y) : Mark Q a x y := ⟨_,revFits h y,s.2⟩

theorem Mark.same (p : Mark Q a x y) (e : succ Q a x = succ Q b x) : Mark Q b x y := by
  obtain ⟨c,h,d⟩ := p
  refine ⟨c,h,?_,d.after,?_,?_⟩
  · unfold On
    rw [← e]
    exact d.before
  · unfold Update
    rw [← e]
    exact d.update
  · unfold Around
    rw [← e]
    exact d.only

def InGroup (Q : Host) (a : Choice) (x y z : V) :=
  Sw Q a x y ∧ Around Q (rev Q a y) x y z ∧ z ≠ y ∧ ¬ Q.adj y z

def Interior (Q : Host) (a : Choice) (x z : V) := ∃ y, InGroup Q a x y z

theorem interiors (h : Fits Q a) (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a)
    (hi : degree Q x ≤ 12) : Groups (Sw Q a x) (Interior Q a x) 2 := by
  refine ⟨InGroup Q a x,?_,fun y _ t => ⟨y,t⟩,?_⟩
  · intro y s
    exact Nat.le_trans (inside (revFits h y) k (o _ (revFits h y)) s.2.after)
      (count_mono fun _ p => ⟨s,p⟩)
  intro i j _ u v
  exact Mark.unique h k o hi (Sw.mark h u.1) (Sw.mark h v.1)

theorem feeds (h : Fits Q a) (inr : Interior Q a x z) : Q.adj x z ∧ ¬ On Q a x z := by
  obtain ⟨y,s,r,n,_⟩ := inr
  exact ⟨close (revFits h y) s.2.after.1 r,s.2.off ⟨r,n⟩⟩

theorem interiorMark (h : Fits Q a) (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a)
    (hi : degree Q x ≤ 12) (inr : Interior Q a x z) (p : On Q a z x)
    (one : ¬ Two Q a z) : Mark Q a z x := by
  obtain ⟨y,s,r,n,e⟩ := inr
  have f := revFits h y
  have no := noChange h n (fun q => e q.1)
  have p' : On Q (rev Q a y) z x := by
    unfold On
    rw [no]
    exact p
  have q := On.along f s.2.after r
  rcases double f k o p' q with a₁|a₂|a₃|a₄
  · exact (Sw.mark f a₁).same no
  · exact (one ((Lost.before f a₂).same no)).elim
  · have back : Mark Q (rev Q a y) x y := ⟨a,h,s.2.swap⟩
    exact (n (Mark.unique f k o hi (Sw.mark f a₃) back)).elim
  exact (s.2.swap.notTwo f h k o hi (Lost.before f a₄)).elim

end Erdos151.Order67.Master.Orbit
