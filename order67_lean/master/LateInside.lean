import order67_lean.master.LateRings

/-! The two second neighbours on an odd ring of length at least five
are distinct. Neither can be adjacent to the starting vertex. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch

variable {Q : Host} {a : Choice} {x y : V}

theorem inside (h : Fits Q a) (k : K4Free Q) (o : OddCycles Q a) (p : On Q a x y) :
    2 ≤ count (fun z => Around Q a x y z ∧ z ≠ y ∧ ¬ Q.adj y z) := by
  obtain ⟨n,r⟩ := p.2.first
  have len := (long h k o p.1 r).1
  let w := walk (succ Q a x) y
  have near (i : Nat) : Q.adj x (w i) := close h p.1 ⟨i,rfl⟩
  have edge (i : Nat) : Q.adj (w i) (w (i+1)) := by
    change Q.adj (w i) (walk (succ Q a x) y (i+1))
    rw [step]
    exact (spoke h (near i)).2.1
  have first : ¬ Q.adj y (w 2) :=
    fun e => k x y (w 1) (w 2) p.1 (near 1) (near 2) ⟨edge 0,edge 1,Q.symm e⟩
  have last : ¬ Q.adj y (w (n-1)) := by
    have back := edge n
    rw [show w (n+1) = y from r.returns] at back
    have prev := edge (n-1)
    rw [show n-1+1 = n by omega] at prev
    exact fun e => k x (w (n-1)) (w n) y (near (n-1)) (near n) p.1 ⟨prev,back,e⟩
  have diff : w 2 ≠ w (n-1) := by
    intro e
    have eq := r.inj (i := 2) (j := n-1) (by omega) (by omega) e
    omega
  have away : w (n-1) ≠ y := by
    rw [show n-1 = n-2+1 by omega]
    exact r.least _ (by omega)
  have two : 2 = count (fun z => z = w 2) + count (fun z => z = w (n-1)) := by
    rw [count_singleton,count_singleton]
  rw [two]
  apply count_disjoint_le
  · rintro _ rfl
    exact ⟨⟨2,rfl⟩,r.least 1 (by omega),first⟩
  · rintro _ rfl
    exact ⟨⟨n-1,rfl⟩,away,last⟩
  exact fun _ u v => diff (u.symm.trans v)

end Erdos151.Order67.Master.Orbit
