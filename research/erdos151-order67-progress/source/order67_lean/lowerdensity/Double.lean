import order67_lean.lowerdensity.Shade
import order67_lean.lowerdensity.Count
import order67_lean.lowerdensity.Orientation

/-! Strict rank at low excess when all degrees are eight or nine.
This avoids enumerating any multiset of incidence types. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41 Lower33
variable {Q : Host} {a : Arrows Q} {x y j k : V} {S T : Set67}

private theorem diff {v w : V} (e : Q.adj v w) : v ≠ w :=
  fun t => Q.loopless w (t ▸ e)

/-- k precedes x at y. On the x side it cannot receive a positive sign
in a backwards colouring from all predecessors of y. Otherwise flip
the y side and give the common edge the negative sign. -/
theorem not_positive (r : Ring a y T) (hx : T x) (hk : T k) (fk : a.f y k = x)
    (p : Shade a x y (fun _ => True) k true) : False := by
  have e := r.sub _ hx
  let B : Set67 := fun u => u = k
  have next := shade_next r hx hk fk (B := B) rfl
  let u := paint a x y (fun _ => True) (some false) false
  let v := paint a y x B (some false) true
  refine a.forbidPair (diff (Q.symm e)) u v (by simp [u,v]) (paint_adj (Q.symm e))
    (paint_adj e) ⟨y,false,paint_root ..⟩ ?_ ?_ ?_
  · intro b h
    simp only [u,paint_root] at h
    cases h
    exact .inr (next.paints _ _)
  · intro z b n h
    rcases paint_rule n h with t|⟨eq,_,rfl⟩
    · exact .inl t
    left
    rw [eq]
    exact paint_root ..
  · intro z b n h
    rcases paint_rule n h with t|⟨eq,hk',rfl⟩
    · exact .inl t
    change z = k at hk'
    subst z
    exact .inr ⟨eq,p.paints _ _⟩

/-- With both opposite positions in the predecessor trees and negative,
leave xy unsigned. Each predecessor finds its opposite in the other tree. -/
theorem not_both_negative (e : Q.adj x y)
    (p : Shade a x y (fun z => z = j) k false)
    (q : Shade a y x (fun z => z = k) j false) : False := by
  let u := paint a x y (fun z => z = j) none false
  let v := paint a y x (fun z => z = k) none false
  refine a.forbidPair (diff e) u v (by simp [u,v]) (paint_adj e)
    (paint_adj (Q.symm e)) ⟨k,false,p.paints _ _⟩ ?_ ?_ ?_
  · intro b h
    simp [u] at h
  · intro z b n h
    rcases paint_rule n h with t|⟨eq,hj,rfl⟩
    · exact .inl t
    change z = j at hj
    subst z
    exact .inr ⟨eq,q.paints _ _⟩
  · intro z b n h
    rcases paint_rule n h with t|⟨eq,hk,rfl⟩
    · exact .inl t
    change z = k at hk
    subst z
    exact .inr ⟨eq,p.paints _ _⟩

/-- If k is missing from the predecessor tree it feeds into y. One
or three steps would give a positive sign, and two would give a K₄. -/
theorem pay_or_negative (four : K4Free Q) (d : degree Q x ≤ 9)
    (r : Ring a x S) (s : Ring a y T) (hy : S y) (hx : T x)
    (hj : S j) (fj : a.f x j = y) (hk : T k) (fk : a.f y k = x) :
    Paid a x S y ∨ Shade a x y (fun z => z = j) k false := by
  have e := s.sub _ hk
  have g := a.turn e
  rw [fk] at g
  have edge := Q.symm g
  have n := Ne.symm (diff e)
  have no := not_positive s hx hk fk
  by_cases h : ∃ b, Shade a x y (fun z => z = j) k b
  · obtain ⟨b,t⟩ := h
    cases b
    · exact .inr t
    exact (no (t.mono (fun _ _ => trivial))).elim
  have feed := unshaded (B := fun z => z = j) r four d hy hj fj rfl edge n h
  have f : a.f x k ≠ y := fun eq => no (.last edge n eq trivial)
  left
  refine pay r four hy edge e feed f ?_
  intro t
  have u := a.step _ _ edge
  have v := a.step _ _ u
  have ne : a.f x (a.f x k) ≠ y := fun eq =>
    Q.loopless _ (by have w := a.turn v; rw [t,eq] at w; exact w)
  exact no (.prev (b := false) edge n (.prev (b := true) u f (.last v ne t trivial)))

theorem double_paid (four : K4Free Q) (hi : ∀ x, support Q x → degree Q x ≤ 9)
    (r : Ring a x S) (s : Ring a y T) (hy : S y) (hx : T x) :
    Paid a x S y ∨ Paid a y T x := by
  obtain ⟨j,hj,fj⟩ := r.prev _ hy
  obtain ⟨k,hk,fk⟩ := s.prev _ hx
  have e := r.sub _ hy
  rcases pay_or_negative four (hi x ⟨y,e⟩) r s hy hx hj fj hk fk with p|p
  · exact .inl p
  rcases pay_or_negative four (hi y ⟨x,Q.symm e⟩) s r hx hy hk fk hj fj with q|q
  · exact .inr q
  exact (not_both_negative e p q).elim

theorem square_bound (four : K4Free Q) (m : Minimal Q)
    (hi : ∀ x, support Q x → degree Q x ≤ 9) (eq : triangles Q = edges Q) :
    2 * (order Q : Int) ≤ 3 * exc Q := by
  obtain ⟨a⟩ := orientation m eq
  exact ring_count a four m hi (fun _ _ _ _ r s => double_paid four hi r s)

end Erdos151.Order67.LowerDensity
