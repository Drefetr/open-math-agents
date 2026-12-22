import order67_lean.master.SmallScreenTenOrbit

/-! Record exterior colour queries on a link. The certificates below
give admissible assignments of the remaining spokes. -/
namespace Erdos151.Order67.Master.StarGame
open Reduction Exterior41 PathRank R13.Endpoint
open private paintSpoke paintAt from order67_lean.master.SmallScreenEndpoint

variable {Q : Host} {r : List Nat} {v : V} {c : Paint}

abbrev Marks (r : List Nat) := List (Slot r × Slot r × Bool)

def Known (a : Frame Q v r) (c : Paint) (m : Marks r) :=
  ∀ p ∈ m, c (a.f p.1) (a.f p.2.1) = p.2.2

theorem Known.add {a : Frame Q v r} {m : Marks r} (h : Known a c m)
    {i j : Slot r} {b : Bool} (e : c (a.f i) (a.f j) = b) :
    Known a c ((i,j,b)::m) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|t
  · exact e
  exact h _ t

def clear (i j : Slot r) (m : Marks r) (s : Nat) : Bool :=
  (List.finRange r.length).all fun u =>
    (List.finRange r.length).all fun w =>
      u == i || u == j || w == i || w == j || !(r.get u).testBit w.val ||
      s.testBit u.val != s.testBit w.val ||
      m.any fun p => s.testBit u.val != p.2.2 && sameEdge u w p.1 p.2.1

def Outside (Q : Host) (v x y : V) (c : Paint) (f : Word) : Prop :=
  ∀ i j, ¬ pair v x i → ¬ pair v x j → Q.adj y i → Q.adj y j → Q.adj i j →
    ¬ (f i = c i j ∧ c i j = f j)

theorem clear_ok {a : Frame Q v r} {i j : Slot r} {m : Marks r} {s : Nat}
    (sym : ∀ x y, c x y = c y x) (old : Known a c m) (ok : clear i j m s = true) :
    Outside Q (a.f i) (a.f j) v c (paintSpoke a s) := by
  rintro x y hx hy vx vy xy ⟨one,two⟩
  obtain ⟨u,rfl⟩ := a.onto _ vx
  obtain ⟨w,rfl⟩ := a.onto _ vy
  rw [paintAt] at one two
  have ui : u ≠ i := fun e => hx (.inl (congrArg a.f e))
  have uj : u ≠ j := fun e => hx (.inr (congrArg a.f e))
  have wi : w ≠ i := fun e => hy (.inl (congrArg a.f e))
  have wj : w ≠ j := fun e => hy (.inr (congrArg a.f e))
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok u (List.mem_finRange _)) w (List.mem_finRange _)
  simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_true,
    ui,uj,wi,wj,(a.row u w).mpr xy,one,← two,not_true_eq_false,ne_eq,
    Bool.false_eq_true,false_or,List.any_eq_true,sameEdge] at t
  obtain ⟨⟨p,q,b⟩,hit,bad,choice⟩ := t
  have e := old _ hit
  change c (a.f p) (a.f q) = b at e
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bad e
  exact bad ((sym _ _).trans e)

inductive Plan (r : List Nat)
  | read (u v : Slot r) (l h : Plan r)
  | play (s t : Nat)

def test (i j k l : Slot r) (same : Bool) (m : Marks r) : Plan r → Bool
  | .read u v a b => test i j k l same ((u,v,false)::m) a && test i j k l same ((u,v,true)::m) b
  | .play s t => clear i j m s &&
      (if same then s.testBit k.val == s.testBit l.val
      else clear i j m t && (s.testBit k.val != t.testBit k.val || s.testBit l.val != t.testBit l.val))

def Response (Q : Host) (v x y u w : V) (c : Paint) (same : Bool) : Prop :=
  ∃ f g, Outside Q v x y c f ∧ Outside Q v x y c g ∧
    (if same then f u = f w else f u ≠ g u ∨ f w ≠ g w)

theorem respond {a : Frame Q v r} {i j k l : Slot r} {m : Marks r} {same : Bool}
    (sym : ∀ x y, c x y = c y x) (old : Known a c m)
    (t : Plan r) (ok : test i j k l same m t = true) :
    Response Q (a.f i) (a.f j) v (a.f k) (a.f l) c same := by
  induction t generalizing m with
  | read u w low high lo hi =>
    rw [test,Bool.and_eq_true] at ok
    cases e : c (a.f u) (a.f w)
    · exact lo (old.add e) ok.1
    exact hi (old.add e) ok.2
  | play s t =>
    rw [test,Bool.and_eq_true] at ok
    have legal := clear_ok sym old ok.1
    cases same
    · have p := ok.2
      simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at p
      exact ⟨_,_,legal,clear_ok sym old p.1,by simp only [paintAt,Bool.false_eq_true,if_false];exact p.2⟩
    exact ⟨_,_,legal,legal,by simpa only [paintAt,if_true,beq_iff_eq] using ok.2⟩

structure Entry (r : List Nat) where
  i : Slot r
  j : Slot r
  k : Slot r
  l : Slot r
  same : Bool
  plan : Plan r

def Entry.ok (e : Entry r) := test e.i e.j e.k e.l e.same [] e.plan

def covered (p : List (Entry r)) : Bool :=
  (List.finRange r.length).all fun i =>
    let N := (List.finRange r.length).filter (fun j => (r.get i).testBit j.val)
    N.all fun j => N.all fun k => N.all fun l =>
      j == k || j == l || k == l ||
      p.any fun e => e.i == i && e.j == j && e.k == k && e.l == l &&
        e.same == (bits r.length (r.get i) == 4)

structure Batch where
  rows : List Nat
  entries : List (Entry rows)

def Batch.ok (b : Batch) : Bool := b.entries.all Entry.ok && covered b.entries

end Erdos151.Order67.Master.StarGame
