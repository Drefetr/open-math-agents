import order67_lean.master.LateReverse

/-! A simultaneous reversal preserves the cycle decomposition at its
own root. Gains elsewhere must create a new cycle through the changed
position and can be charged to nested or disjoint original subtrees. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch
open scoped Classical

variable {Q : Host} {a b : Choice} {x y z w : V}

theorem inv (h : Fits Q a) (p : On Q a x y) :
    succ Q (rev Q a x) x (succ Q a x y) = y := by
  obtain ⟨n,r⟩ := (p.2.down next).first
  have q := On.along h p next
  rw [symm (revFits h x) q.1,revPred h q r,← r.last p.2 rfl]

theorem old_back (h : Fits Q a) (p : On Q a x y) (reach : Around Q a x y z) :
    Around Q (rev Q a x) x z y := by
  obtain ⟨n,rfl⟩ := reach
  induction n with
  | zero => exact here
  | succ n ih =>
    have t := inv h (On.along h p (z := walk (succ Q a x) y n) ⟨n,rfl⟩)
    rw [step]
    have a' : Reaches (succ Q (rev Q a x) x) (succ Q a x (walk (succ Q a x) y n))
        (walk (succ Q a x) y n) := ⟨1,by rw [step,zero,t]⟩
    exact a'.thenGo ih

theorem untouched (h : Fits Q a) (e : Q.adj x y) (no : ¬ On Q a x y) :
    succ Q (rev Q a x) x y = succ Q a x y := by
  rw [symm (revFits h x) e,unchanged h (fun eq => Q.loopless _ (eq ▸ e)) (.inr no),symm h (Q.symm e)]

theorem eventuallyOn (h : Fits Q a) (e : Q.adj x y) :
    ∃ z, Around Q (rev Q a x) x y z ∧ On Q a x z := by
  obtain ⟨z,⟨n,rfl⟩,l⟩ := eventual (succ Q a x) y
  apply Classical.byContradiction
  intro no
  have follow (k : Nat) : Around Q (rev Q a x) x y (walk (succ Q a x) y k) := by
    induction k with
    | zero => exact here
    | succ k ih =>
      have eq := untouched h (close h e (z := walk (succ Q a x) y k) ⟨k,rfl⟩)
        (fun p => no ⟨_,ih,p⟩)
      rw [step,← eq]
      exact Reaches.thenGo ih next
  exact no ⟨_,follow n,close h e ⟨n,rfl⟩,l⟩

theorem rootOn (h : Fits Q a) (p : On Q (rev Q a x) x y) : On Q a x y := by
  obtain ⟨z,reach,q⟩ := eventuallyOn h p.1
  refine (p.2.back reach).keeps (P := On Q a x) q ?_
  intro i hi
  obtain ⟨n,r⟩ := hi.2.first
  rw [symm (revFits h x) hi.1,revPred h hi r]
  exact On.along h hi ⟨n,rfl⟩

theorem rootTwo (h : Fits Q a) (t : Two Q (rev Q a x) x) : Two Q a x := by
  obtain ⟨y,z,p,q,no⟩ := t
  exact ⟨y,z,rootOn h p,rootOn h q,fun r => no (q.2.back (old_back h (rootOn h p) r))⟩

theorem noChange (h : Fits Q a) (xy : x ≠ y) (n : ¬ On Q a y x) :
    succ Q (rev Q a y) x = succ Q a x :=
  funext fun _ => unchanged h xy (.inr n)

theorem Two.same (p : Two Q a x) (e : succ Q a x = succ Q b x) : Two Q b x := by
  unfold Two On Around at *
  rw [e] at p
  exact p

def Gain (Q : Host) (a : Choice) (x y : V) :=
  ¬ Two Q a x ∧ Two Q (rev Q a y) x

theorem Gain.base (h : Fits Q a) (g : Gain Q a x y) : On Q a y x := by
  by_cases eq : x = y
  · subst x
    exact (g.1 (rootTwo h g.2)).elim
  exact Classical.byContradiction fun n => g.1 (g.2.same (noChange h eq n))

theorem On.move {b : Choice} (p : On Q a x z) (u : Update (succ Q a x) (succ Q b x) y)
    (no : ¬ Around Q a x z y) : On Q b x z :=
  ⟨p.1,p.2.transfer u no⟩

theorem avoid {b : Choice} (u : Update (succ Q a x) (succ Q b x) y)
    (no : ¬ Around Q a x z y) : ¬ Around Q b x z y := by
  intro r
  obtain ⟨i,rfl'⟩ := r
  have go (n : Nat) : Around Q a x z (walk (succ Q b x) z n) := by
    induction n with
    | zero => exact here
    | succ n ih =>
      rw [step,u _ (fun e => no (e ▸ ih))]
      exact Reaches.thenGo ih next
  exact no (rfl' ▸ go i)

theorem Gain.fresh (h : Fits Q a) (g : Gain Q a x y) :
    On Q (rev Q a y) x y ∧ ¬ On Q a x y := by
  have e := Q.symm (Gain.base h g).1
  have u := (revUpdate h e).symm
  obtain ⟨v,w,p,q,ne⟩ := g.2
  have diff : ¬ Around Q (rev Q a y) x v y ∨ ¬ Around Q (rev Q a y) x w y :=
    Classical.or_iff_not_imp_left.mpr fun r a => separate p q ne y
      (Classical.byContradiction r) a
  constructor
  · apply Classical.byContradiction
    intro no
    have pv : ¬ Around Q (rev Q a y) x v y := fun r => no ⟨e,p.2.down r⟩
    have pw : ¬ Around Q (rev Q a y) x w y := fun r => no ⟨e,q.2.down r⟩
    exact g.1 ⟨v,w,p.move u pv,q.move u pw,
      fun r => ne (Reaches.transfer r u.symm (avoid u pv))⟩
  intro old
  rcases diff with l|r
  · exact g.1 ⟨v,y,p.move u l,old,avoid u l⟩
  exact g.1 ⟨w,y,q.move u r,old,avoid u r⟩

def Tree (Q : Host) (a : Choice) (x y z : V) := Q.adj x z ∧ Around Q a x z y

theorem Gain.off (h : Fits Q a) (g : Gain Q a x y) (t : Tree Q a x y z) : ¬ On Q a x z :=
  fun old => (Gain.fresh h g).2 (On.along h old t.2)

theorem Gain.ring (h : Fits Q a) (g : Gain Q a x y) :
    Ring Q (rev Q a y) x (Tree Q a x y) := by
  have p := (Gain.fresh h g).1
  apply ring_mono (circle (revFits h y) p)
  intro z r
  refine ⟨close (revFits h y) p.1 r,?_⟩
  exact Classical.byContradiction fun no => avoid (revUpdate h p.1) no (p.2.back r)

theorem Gain.laminar (h : Fits Q a) (g : Gain Q a x y) (g' : Gain Q a x z) (ne : y ≠ z) :
    (∀ i, Tree Q a x y i → ¬ Tree Q a x z i) ∨
    ((∀ i, Tree Q a x y i → Tree Q a x z i) ∧ ∃ i, Tree Q a x z i ∧ ¬ Tree Q a x y i) ∨
    ((∀ i, Tree Q a x z i → Tree Q a x y i) ∧ ∃ i, Tree Q a x y i ∧ ¬ Tree Q a x z i) := by
  have only {u v} (a₁ : Gain Q a x u) (a₂ : Gain Q a x v) (d : u ≠ v)
      (uv : Around Q a x u v) :
      (∀ i, Tree Q a x u i → Tree Q a x v i) ∧ ∃ i, Tree Q a x v i ∧ ¬ Tree Q a x u i := by
    have e := Q.symm (Gain.base h a₂).1
    exact ⟨fun _ t => ⟨t.1,Reaches.thenGo t.2 uv⟩,v,⟨e,here⟩,
      fun t => Gain.off h a₁ t ⟨e,ofPair t.2 uv d.symm⟩⟩
  by_cases yz : Around Q a x y z
  · exact .inr (.inl (only g g' ne yz))
  by_cases zy : Around Q a x z y
  · exact .inr (.inr (only g' g ne.symm zy))
  exact .inl fun _ u v => (Reaches.total u.2 v.2).elim yz zy

end Erdos151.Order67.Master.Orbit
