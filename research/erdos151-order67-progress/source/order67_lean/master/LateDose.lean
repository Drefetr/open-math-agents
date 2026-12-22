import order67_lean.master.LateCarve

/-! Check compulsory incidences at one position of an upper graph.
A failed edge creates a triangle-free eight avoiding both bare pairs.
Eight such failures at one position violate its degree bound. -/
namespace Erdos151.Order67.Master.Region14.Quad
open Reduction Exterior41 Weighted27
open scoped Classical

structure Matrix where
  x : Nat
  z : Nat
  r : Rows

def pos (m : Nat) (i : Pt) := m.testBit i.val = true

def permit (t : Matrix) (m : Nat) :=
  !(m.testBit t.x && m.testBit 13) && !(m.testBit t.z && m.testBit 14)

def image (f : Pt → Pt) (p : Part) : Part := fun v => ∃ i, p i ∧ f i = v

structure Bounded (e : Ends) (H : Net) (t : Matrix) where
  f : Pt → Pt
  inj : ∀ i j, f i = f j → i = j
  safe : ∀ m, permit t m = true → Clear e (image f (pos m))
  upper : ∀ i j, H.adj (f i) (f j) → pos (row t.r i.val) j

def size (m : Nat) := ((List.finRange 15).filter fun i => m.testBit i.val).length

def none (r : Rows) (m : Nat) : Bool :=
  (List.range 15).all fun i => !(m.testBit i) ||
    (List.range 15).all fun j => !((m &&& row r i).testBit j) ||
      ((m &&& row r i) &&& row r j == 0)

theorem and_pos (m n : Nat) (i : Pt) : pos (m &&& n) i ↔ pos m i ∧ pos n i := by
  simp [pos,Nat.testBit_and]

theorem zero_pos (i : Pt) : ¬ pos 0 i := by simp [pos,Nat.zero_testBit]

theorem unset_pos (r : Rows) (i j : Nat) (x y : Pt) :
    pos (row (unset r i j) x.val) y ↔
      pos (row r x.val) y ∧ ((x.val = i ∧ y.val = j) → False) := by
  unfold unset row
  rw [List.getElem?_set]
  by_cases e : i = x.val
  · subst i
    by_cases h : x.val < r.length
    · simp only [if_pos h,if_true,Option.getD_some]
      unfold pos cutPos Panel.except
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
      by_cases f : j = y.val
      · simp [f]
      simp [f,Ne.symm f]
    simp [h,zero_pos]
  simp [e,Ne.symm e]

variable {e : Ends} {H W : Net} {t : Matrix} {r : Rows} {m : Nat}
variable (a : Bounded e H t)

theorem Bounded.smaller (a : Bounded e H t) (s : Sub W H) : Nonempty (Bounded e W t) :=
  ⟨⟨a.f,a.inj,a.safe,fun _ _ z => a.upper _ _ (s z)⟩⟩

theorem counted (m : Nat) : count (image a.f (pos m)) = size m := by
  unfold count size
  rw [← List.length_map (f := a.f) (as := (List.finRange 15).filter fun i => m.testBit i.val)]
  apply List.Perm.length_eq
  have nd := List.Nodup.sublist
    (List.filter_sublist (p := fun i : Pt => m.testBit i.val)) (List.nodup_finRange 15)
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange 15)) (List.Pairwise.map a.f
      (fun i j ne eq => ne (a.inj i j eq)) nd)).mpr
  intro v
  simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq];rfl

theorem room (sub : ∀ i j, H.adj (a.f i) (a.f j) → pos (row r i.val) j)
    (h : none r m = true) : TF H (image a.f (pos m)) := by
  rintro _ _ _ ⟨i,p,rfl⟩ ⟨j,q,rfl⟩ ⟨k,u,rfl⟩ ⟨x,y,z⟩
  have o := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have ij := (and_pos _ _ j).mpr ⟨q,sub _ _ x⟩
  have ik := (and_pos _ _ k).mpr ⟨u,sub _ _ (H.symm z)⟩
  have all := (and_pos _ _ k).mpr ⟨ik,sub _ _ y⟩
  unfold pos at p ij
  simp only [p,Bool.not_true,Bool.false_or] at o
  have v := List.all_eq_true.mp o j.val (List.mem_range.mpr j.isLt)
  simp only [ij,Bool.not_true,Bool.false_or,beq_iff_eq] at v
  exact zero_pos k (v ▸ all)

def force (t : Matrix) (i j q : Nat) : Bool :=
  permit t q && size q == 8 && none (remove t.r i j) q

theorem compelled (h : Real e H) (i j : Pt)
    (ok : force t i.val j.val m = true) : H.adj (a.f i) (a.f j) := by
  apply Classical.byContradiction
  intro miss
  simp only [force,Bool.and_eq_true,beq_iff_eq] at ok
  have z := h.cap _ (a.safe _ ok.1.1) (room a (r := remove t.r i.val j.val) (by
    intro u v s
    refine (unset_pos _ _ _ _ _).mpr ⟨(unset_pos _ _ _ _ _).mpr ⟨a.upper _ _ s,?_⟩,?_⟩
    · rintro ⟨u',v'⟩
      exact miss (Fin.ext u' ▸ Fin.ext v' ▸ s)
    rintro ⟨u',v'⟩
    exact miss (H.symm (Fin.ext u' ▸ Fin.ext v' ▸ s))) ok.2)
  rw [counted,ok.1.2] at z
  omega

def over (t : Matrix) (i s : Nat) (wits : List Nat) : Bool :=
  i < 15 && size s == 8 &&
    (List.range 15).all fun j => !(s.testBit j) || wits.any fun q => force t i j q

def impossible (t : Matrix) := ∀ e H, Real e H → Bounded e H t → False

theorem overload (t : Matrix) (i s : Nat) (wits : List Nat) (ok : over t i s wits = true) :
    impossible t := by
  intro e H h b
  simp only [over,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let u : Pt := ⟨i,ok.1.1⟩
  have le : count (image b.f (pos s)) ≤ count (H.adj (b.f u)) := by
    apply count_mono
    rintro _ ⟨j,p,rfl⟩
    have q := List.all_eq_true.mp ok.2 j.val (List.mem_range.mpr j.isLt)
    unfold pos at p
    simp only [p,Bool.not_true,Bool.false_or] at q
    obtain ⟨m,_,f⟩ := List.any_eq_true.mp q
    exact compelled b h u j f
  have c := h.limit (b.f u)
  rw [counted,ok.1.2] at le
  omega

end Erdos151.Order67.Master.Region14.Quad
