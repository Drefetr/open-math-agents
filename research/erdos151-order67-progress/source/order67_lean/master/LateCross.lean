import order67_lean.master.LateJoin
import order67_lean.master.LateReverse

/-! The two endpoint reversals cannot both retain a vertex of their old
cycle away from the common edge. Removing the common edge from each new
cycle gives two paths in the original assignment. The final arc of each
path can turn onto the first edge of the other at the old predecessor. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch

variable {Q : Host} {a : Choice} {x y : V} {m n : Nat}

def Overlap (Q : Host) (a : Choice) (x y : V) :=
  On Q (rev Q a y) x y ∧ ∃ z, z ≠ y ∧ Around Q a x y z ∧ Around Q (rev Q a y) x y z

private noncomputable def edgesAfter (Q : Host) (a : Choice) (x y : V) (i : Nat) :=
  pair x (walk (succ Q (rev Q a y) x) y (i+1))

private theorem distinctAfter (r : First (succ Q (rev Q a y) x) y m) :
    ∀ i j, i < m → j < m → edgesAfter Q a x y i = edgesAfter Q a x y j → i = j := by
  intro i j hi hj e
  exact Nat.succ.inj (r.inj hi hj (single e))

private theorem arcsAfter (h : Fits Q a) (e : Q.adj x y)
    (r : First (succ Q (rev Q a y) x) y m) :
    ∀ i, i+1 < m → Arc Q a (edgesAfter Q a x y i) (edgesAfter Q a x y (i+1)) := by
  intro i hi
  have near := close (revFits h y) e (z := walk (succ Q (rev Q a y) x) y (i+1)) ⟨_,rfl⟩
  unfold edgesAfter
  rw [step (i := i+1),revUpdate h e _ (r.least _ (by omega))]
  exact (spoke h near).2.2.1

private theorem turnAfter (h : Fits Q a) (p : On Q a x y) (A : Overlap Q a x y)
    (pm : 0 < m) (r : First (succ Q (rev Q a y) x) y m) :
    Arc Q a (edgesAfter Q a x y (m-1)) (edgesAfter Q a y x 0) := by
  obtain ⟨n,f⟩ := p.2.first
  obtain ⟨z,ne,u,v⟩ := A.2
  have same := f.overlap r (revUpdate h p.1) ne u v
  have near := close h p.1 (z := walk (succ Q a x) y n) ⟨_,rfl⟩
  have turn := (spoke h near).2.2.2
  have back : succ Q a x (walk (succ Q a x) y n) = y := f.returns
  rw [back,comm _ y] at turn
  unfold edgesAfter
  rw [Nat.sub_add_cancel pm,← same,step (i := 0),zero,revPred h p f]
  exact turn

theorem cross (h : Fits Q a) (k : K4Free Q) (o : ∀ b, Fits Q b → OddCycles Q b)
    (p : On Q a x y) (q : On Q a y x) (A : Overlap Q a x y) (B : Overlap Q a y x) : False := by
  obtain ⟨m,r⟩ := A.1.2.first
  obtain ⟨n,s⟩ := B.1.2.first
  obtain ⟨hm,em⟩ := long (revFits h y) k (o _ (revFits h y)) p.1 r
  obtain ⟨hn,en⟩ := long (revFits h x) k (o _ (revFits h x)) q.1 s
  refine joinImpossible h (o a h) (m := m) (n := n) (by omega) (by omega) (by omega)
    (distinctAfter r) (distinctAfter s) ?_ (arcsAfter h p.1 r) (turnAfter h p A (by omega) r)
    (arcsAfter h q.1 s) (turnAfter h q B (by omega) s)
  intro i j hi hj e
  rcases eqs e with eq|eq
  · exact Q.loopless y (eq.1 ▸ p.1)
  exact r.least i hi eq.2

end Erdos151.Order67.Master.Orbit
