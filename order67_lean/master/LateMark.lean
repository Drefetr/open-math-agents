import order67_lean.master.LateGain

/-! At degree at most twelve no two switches can have distinct marks.
This is true even when their targets come from unrelated assignments. -/
namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41 Floor125 Switch

variable {Q : Host} {a b c : Choice} {x y z w : V}

structure Changed (Q : Host) (a b : Choice) (x y : V) : Prop where
  before : On Q a x y
  after : On Q b x y
  update : Update (succ Q a x) (succ Q b x) y
  only : ∀ z, z ≠ y → Around Q b x y z → ¬ Around Q a x y z

theorem Changed.swap (d : Changed Q a b x y) : Changed Q b a x y :=
  ⟨d.after,d.before,d.update.symm,fun z n r t => d.only z n t r⟩

def Branch (Q : Host) (b : Choice) (x y z : V) := Around Q b x y z ∧ z ≠ y

theorem branchSize (h : Fits Q b) (k : K4Free Q) (o : OddCycles Q b) (p : On Q b x y) :
    4 ≤ count (Branch Q b x y) := by
  have sum : count (Around Q b x y) ≤ count (Branch Q b x y) + count (fun z => z = y) :=
    count_cover_le fun _ r => (Classical.em _).elim Or.inr (fun ne => .inl ⟨r,ne⟩)
  rw [count_singleton] at sum
  have := size h k o p
  omega

theorem Changed.off (d : Changed Q a b x y) (br : Branch Q b x y z) : ¬ On Q a x z := by
  intro p
  have zy : Around Q a x z y :=
    Classical.byContradiction fun n => avoid d.update n (d.after.2.back br.1)
  exact d.only z br.2 br.1 (p.2.back zy)

theorem Changed.notTwo (d : Changed Q a b x y) (h : Fits Q a) (f : Fits Q b)
    (k : K4Free Q) (o : ∀ a, Fits Q a → OddCycles Q a) (hi : degree Q x ≤ 12) :
    ¬ Two Q a x := by
  intro t
  have := manyOn h k (o a h) t
  have := branchSize f k (o b f) d.after
  have sum : count (On Q a x) + count (Branch Q b x y) ≤ degree Q x :=
    count_disjoint_le (fun _ p => p.1) (fun _ p => close f d.after.1 p.1)
      (fun _ p b => d.off b p)
  omega

theorem Changed.separate (d : Changed Q a b x y) (d' : Changed Q a c x z) (ne : y ≠ z)
    (r : Branch Q b x y w) (s : Branch Q c x z w) : False := by
  have go (j : Nat) : Branch Q b x y (walk (succ Q b x) w j) ∧
      Branch Q c x z (walk (succ Q b x) w j) := by
    induction j with
    | zero => exact ⟨r,s⟩
    | succ j ih =>
      obtain ⟨br,bs⟩ := ih
      let v := walk (succ Q b x) w j
      have by' : Around Q b x y (succ Q b x v) := Reaches.thenGo br.1 next
      have cz : Around Q c x z (succ Q b x v) := by
        rw [d.update v br.2,← d'.update v bs.2]
        exact Reaches.thenGo bs.1 next
      have aux : succ Q b x v ≠ y := by
        intro e
        rw [e] at cz
        exact d'.off (z := y) ⟨cz,ne⟩ d.before
      have aux' : succ Q b x v ≠ z := by
        intro e
        rw [e] at by'
        exact d.off (z := z) ⟨by',ne.symm⟩ d'.before
      rw [step]
      exact ⟨⟨by',aux⟩,⟨cz,aux'⟩⟩
  obtain ⟨i,eq⟩ := d.after.2.back r.1
  exact (go i).1.2 eq

theorem Changed.unique (d : Changed Q a b x y) (d' : Changed Q a c x z)
    (h : Fits Q a) (f : Fits Q b) (g : Fits Q c) (k : K4Free Q)
    (o : ∀ a, Fits Q a → OddCycles Q a) (hi : degree Q x ≤ 12) : y = z := by
  apply Classical.byContradiction
  intro ne
  have := size h k (o a h) d.before
  have := branchSize f k (o b f) d.after
  have := branchSize g k (o c g) d'.after
  let extra := fun w => Branch Q b x y w ∨ Branch Q c x z w
  have split : count (Branch Q b x y) + count (Branch Q c x z) ≤ count extra :=
    count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
      (fun _ => Changed.separate d d' ne)
  have sum : count (Around Q a x y) + count extra ≤ degree Q x :=
    count_disjoint_le (fun _ => close h d.before.1)
      (fun _ p => p.elim (fun t => close f d.after.1 t.1) (fun t => close g d'.after.1 t.1))
      (fun _ p s => s.elim (fun t => d.off t (On.along h d.before p))
        (fun t => d'.off t (On.along h d.before p)))
  omega

def Mark (Q : Host) (a : Choice) (x y : V) := ∃ b, Fits Q b ∧ Changed Q a b x y

theorem Mark.unique (h : Fits Q a) (k : K4Free Q)
    (o : ∀ a, Fits Q a → OddCycles Q a) (hi : degree Q x ≤ 12)
    (p : Mark Q a x y) (q : Mark Q a x z) : y = z := by
  obtain ⟨b,f,d⟩ := p
  obtain ⟨c,g,d'⟩ := q
  exact d.unique d' h f g k o hi

theorem Mark.rooms (h : Fits Q a) (k : K4Free Q)
    (o : ∀ a, Fits Q a → OddCycles Q a) (hi : degree Q x ≤ 12)
    {P : Set67} (sub : ∀ y, P y → Mark Q a x y) :
    Groups P (fun z => Q.adj x z ∧ ¬ On Q a x z) 4 := by
  have pick (y) : ∃ B : Set67, (P y → 4 ≤ count B) ∧ (∀ z, B z → Q.adj x z ∧ ¬ On Q a x z)
      ∧ (∀ z, B z → P y) := by
    by_cases e : P y
    · obtain ⟨b,f,d⟩ := sub y e
      exact ⟨_,fun _ => branchSize f k (o b f) d.after,
        fun _ t => ⟨close f d.after.1 t.1,d.off t⟩,fun _ _ => e⟩
    exact ⟨fun _ => False,fun p => (e p).elim,fun _ t => t.elim,fun _ t => t.elim⟩
  refine ⟨fun y => (pick y).choose,fun y => (pick y).choose_spec.1,
    fun y => (pick y).choose_spec.2.1,?_⟩
  intro i j z a b
  exact Mark.unique h k o hi (sub i ((pick i).choose_spec.2.2 z a))
    (sub j ((pick j).choose_spec.2.2 z b))

end Erdos151.Order67.Master.Orbit
