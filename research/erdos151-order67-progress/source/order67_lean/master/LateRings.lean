import order67_lean.master.LateStar

namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch
open scoped Classical

variable {Q : Host} {a : Choice} {x y z w : V} {n : Nat}

noncomputable def orbit (Q : Host) (a : Choice) (x y : V) (n : Nat) :=
  fun i : Fin (n+1) => walk (succ Q a x) y i.val

theorem arcCycle (h : Fits Q a) (e : Q.adj x y) (r : First (succ Q a x) y n) :
    DirectedCycle Q a (fun i => pair x (orbit Q a x y n i)) ∧
      (∀ i, Q.adj (orbit Q a x y n i) (orbit Q a x y n (i+1))) := by
  have eq (i) : orbit Q a x y n (i+1) = succ Q a x (orbit Q a x y n i) := by
    unfold orbit
    rw [Fin.val_add_one]
    split
    · rename_i l
      rw [l,Fin.val_last]
      rw [← step (f := succ Q a x),r.returns,zero]
    rfl
  have near (i) : Q.adj x (orbit Q a x y n i) := close h e ⟨_,rfl⟩
  refine ⟨⟨fun i j a => Fin.ext (r.inj (by omega) (by omega) (single a)),?_⟩,?_⟩
  · intro i
    rw [eq]
    exact (spoke h (near i)).2.2.1
  · intro i
    rw [eq]
    exact (spoke h (near i)).2.1

theorem circle (h : Fits Q a) (on : On Q a x y) : Ring Q a x (Around Q a x y) := by
  obtain ⟨n,r⟩ := on.2.first
  obtain ⟨cy,step⟩ := arcCycle h on.1 r
  exact ⟨n,orbit Q a x y n,fun i j a => Fin.ext (r.inj (by omega) (by omega) a),
    fun i => ⟨i.val,rfl⟩,fun i => close h on.1 ⟨i.val,rfl⟩,step,cy⟩

theorem size (h : Fits Q a) (four : K4Free Q) (odd : OddCycles Q a) (on : On Q a x y) :
    5 ≤ count (Around Q a x y) := ring_length four odd h (circle h on)

theorem long (h : Fits Q a) (four : K4Free Q) (odd : OddCycles Q a)
    (e : Q.adj x y) (r : First (succ Q a x) y n) : 4 ≤ n ∧ n % 2 = 0 := by
  obtain ⟨cy,step⟩ := arcCycle h e r
  have par := odd h.1 h.2.1 h.2.2 cy
  by_cases l : n = 0
  · subst n
    have d : orbit Q a x y 0 0 = orbit Q a x y 0 (0+1) := rfl
    exact (Q.loopless _ (d ▸ step 0)).elim
  by_cases l : n = 2
  · subst n
    let p := orbit Q a x y 2
    have near (i) : Q.adj x (p i) := close h e ⟨i.val,rfl⟩
    exact (four x (p 0) (p 1) (p 2) (near 0) (near 1) (near 2)
      ⟨step 0,step 1,step 2⟩).elim
  omega

theorem someOn (h : Fits Q a) (p : support Q x) : ∃ y, On Q a x y := by
  obtain ⟨w,e⟩ := p
  obtain ⟨y,r,l⟩ := eventual (succ Q a x) w
  exact ⟨y,close h e r,l⟩

def Two (Q : Host) (a : Choice) (x : V) :=
  ∃ y z, On Q a x y ∧ On Q a x z ∧ ¬ Around Q a x y z

theorem separate (_p : On Q a x y) (q : On Q a x z) (ne : ¬ Around Q a x y z) :
    ∀ w, Around Q a x y w → ¬ Around Q a x z w :=
  fun _ yw zw => ne (Reaches.thenGo yw (q.2.back zw))

theorem ring_mono {A B : Set67} (r : Ring Q a x A) (sub : ∀ z, A z → B z) :
    Ring Q a x B := by
  obtain ⟨n,u,inj,mem,rest⟩ := r
  exact ⟨n,u,inj,fun i => sub _ (mem i),rest⟩

theorem two_rings (h : Fits Q a) (t : Two Q a x) :
    ∃ A B : Set67, Ring Q a x A ∧ Ring Q a x B ∧
    (∀ y, A y → On Q a x y) ∧ (∀ y, B y → On Q a x y) ∧ (∀ y, A y → ¬ B y) := by
  obtain ⟨y,z,p,q,d⟩ := t
  exact ⟨_,_,circle h p,circle h q,fun _ => On.along h p,fun _ => On.along h q,
    separate p q d⟩

theorem manyOn (h : Fits Q a) (four : K4Free Q) (odd : OddCycles Q a) (t : Two Q a x) :
    10 ≤ count (On Q a x) := by
  obtain ⟨A,B,r,s,subA,subB,dis⟩ := two_rings h t
  have := ring_length four odd h r
  have := ring_length four odd h s
  have := count_disjoint_le subA subB dis
  omega

end Erdos151.Order67.Master.Orbit
