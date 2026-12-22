import order67_lean.master.LatePanel

/-! A seven-set extending at the two omitted vertices has to be hit by
a contact, or by both endpoints of an edge. Each hit forces more of
the trial row. A short search tree records which seven-set to try next. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

def choices (r : Rows) (p q : Nat) : List Nat :=
  (List.range 14).flatMap fun i =>
    if q.testBit i then
      if p.testBit i then [2^i]
      else ((List.range i).filter fun j =>
        (q &&& row r i).testBit j && !(p.testBit j)).map fun j => 2^i ||| 2^j
    else []

variable {G : Host} {D I S T : Set67} {m n p q u : Nat} {r : Rows}

def Covers (a : Panel G D r) (p : Nat) (I : Set67) :=
  ∀ i, I (a.f i) → bit p i

def Kept (a : Panel G D r) (m : Nat) (S : Set67) :=
  ∀ i, bit m i → S (a.f i)

namespace Kept

variable {a : Panel G D r}

theorem union (l : Kept a m S) (h : Kept a n S) : Kept a (m ||| n) S :=
  fun i v => ((bit_or _ _ _).mp v).elim (l i) (h i)

theorem one {i : Pos} (l : S (a.f i)) : Kept a (2^i.val) S :=
  fun _ v => (bit_single _ _ |>.mp v) ▸ l

theorem none : Kept a 0 S := fun i v => (bit_zero i v).elim

end Kept

namespace Panel
variable {a : Panel G D r}

theorem single {i : Pos} (qi : bit q i) (pi : bit p i) (h : S (a.f i)) :
    ∃ b ∈ choices r p q, Kept a b S := by
  refine ⟨_,?_,Kept.one h⟩
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  unfold bit at qi pi
  simp [qi,pi]

theorem edge {i j : Pos} (lt : j.val < i.val) (qi : bit q i) (qj : bit q j)
    (si : S (a.f i)) (sj : S (a.f j)) (ij : G.adj (a.f i) (a.f j)) :
    ∃ b ∈ choices r p q, Kept a b S := by
  by_cases pi : bit p i
  · exact single qi pi si
  by_cases pj : bit p j
  · exact single qj pj sj
  refine ⟨_,?_,(Kept.one si).union (Kept.one sj)⟩
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  unfold bit at qi pi pj
  simp only [qi,if_true,pi]
  exact List.mem_map.mpr ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr lt,
    Bool.and_eq_true _ _ |>.mpr ⟨(bit_and _ _ j).mpr ⟨qj,(a.adj _ _).mp ij⟩,by simp [pj]⟩⟩,rfl⟩

def Avoids (a : Panel G D r) (u : Nat) (S : Set67) :=
  ∀ i, S (a.f i) → ¬ bit u i

def except (q u : Nat) := q ^^^ (q &&& u)

theorem permit {i : Pos} (out : a.Avoids u S) (qi : bit q i) (s : S (a.f i)) :
    bit (except q u) i := by
  have h := out i s
  unfold bit at *
  simp [except,Nat.testBit_xor,Nat.testBit_and,h,qi]

theorem hit (t : Trial G D I S) (up : Covers a p I) (out : a.Avoids u S)
    (h : free r q = true) (c : pop q = 7) :
    ∃ b ∈ choices r p (except q u), Kept a b S := by
  rcases t.hit _ (a.sub q) ((a.number q).trans c) (a.tf h) with
    ⟨_,⟨i,qi,rfl⟩,s,v⟩ | ⟨_,_,⟨i,qi,rfl⟩,⟨j,qj,rfl⟩,s,v,adj⟩
  · exact single (permit out qi s) (up i v) s
  have l := permit out qi s
  have z := permit out qj v
  rcases Nat.lt_trichotomy i.val j.val with d|d|d
  · exact edge d z l v s (G.symm adj)
  · cases Fin.ext d
    exact (G.loopless _ adj).elim
  exact edge d l z s v adj

end Panel

end Erdos151.Order67.Master.Region14
