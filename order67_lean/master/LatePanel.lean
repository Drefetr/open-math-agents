import order67_lean.master.LateRegion

/-! A panel is an ordinary adjacency matrix. Masks record just the
fourteen positions, regardless of the host in which they occur. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

abbrev Pos := Fin 14
abbrev Rows := List Nat

def row (r : Rows) (i : Nat) : Nat := r[i]?.getD 0

structure Panel (G : Host) (D : Set67) (r : Rows) where
  f : Pos → V
  inj : ∀ i j, f i = f j → i = j
  ran : ∀ v, D v ↔ ∃ i, f i = v
  adj : ∀ i j, G.adj (f i) (f j) ↔ (row r i.val).testBit j.val = true

def bit (m : Nat) (i : Pos) := m.testBit i.val = true

def pop (m : Nat) : Nat :=
  ((List.finRange 14).filter fun i => m.testBit i.val).length

def free (r : Rows) (m : Nat) : Bool :=
  (List.range 14).all fun i => !(m.testBit i) ||
    (List.range 14).all fun j => !((m &&& row r i).testBit j) ||
      ((m &&& row r i) &&& row r j == 0)

variable {G : Host} {D I S T : Set67} {m n : Nat} {r : Rows}

theorem bit_and (m n : Nat) (i : Pos) : bit (m &&& n) i ↔ bit m i ∧ bit n i := by
  simp [bit,Nat.testBit_and]

theorem bit_or (m n : Nat) (i : Pos) : bit (m ||| n) i ↔ bit m i ∨ bit n i := by
  simp [bit,Nat.testBit_or]

theorem bit_single (i j : Pos) : bit (2^i.val) j ↔ i = j := by
  simp [bit,Nat.testBit_two_pow,Fin.ext_iff]

theorem bit_zero (i : Pos) : ¬ bit 0 i := by simp [bit,Nat.zero_testBit]

namespace Panel
variable (a : Panel G D r)

def set (m : Nat) : Set67 := fun v => ∃ i, bit m i ∧ a.f i = v

theorem mem (i : Pos) : D (a.f i) := (a.ran _).mpr ⟨i,rfl⟩

theorem sub (m : Nat) (x) (h : a.set m x) : D x := by
  obtain ⟨i,_,rfl⟩ := h
  exact a.mem _

theorem number (m : Nat) : count (a.set m) = pop m := by
  unfold count pop
  rw [← List.length_map (f := a.f) (as := (List.finRange 14).filter fun i => m.testBit i.val)]
  apply List.Perm.length_eq
  have nd := List.Nodup.sublist
    (List.filter_sublist (p := fun i : Pos => m.testBit i.val)) (List.nodup_finRange 14)
  apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange 67)) (List.Pairwise.map a.f
      (fun i j ne e => ne (a.inj i j e)) nd)).mpr
  intro v
  simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq];rfl

theorem degree (i : Pos) : into G D (a.f i) = pop (row r i.val) := by
  rw [← a.number]
  apply congrArg count
  funext v
  apply propext
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨j,rfl⟩ := (a.ran _).mp e
    exact ⟨_,(a.adj _ _).mp h,rfl⟩
  rintro ⟨j,b,rfl⟩
  exact ⟨a.mem j,(a.adj _ _).mpr b⟩

theorem tf (h : free r m = true) : NoTriangle G (a.set m) := by
  rintro _ _ _ ⟨i,p,rfl⟩ ⟨j,q,rfl⟩ ⟨k,t,rfl⟩ ⟨x,y,z⟩
  have u := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have ij := (bit_and _ _ j).mpr ⟨q,(a.adj _ _).mp x⟩
  have ik := (bit_and _ _ k).mpr ⟨t,(a.adj _ _).mp (G.symm z)⟩
  have all := (bit_and _ _ k).mpr ⟨ik,(a.adj _ _).mp y⟩
  unfold bit at p ij
  simp only [p,Bool.not_true,Bool.false_or] at u
  have v := List.all_eq_true.mp u j.val (List.mem_range.mpr j.isLt)
  simp only [ij,Bool.not_true,Bool.false_or,beq_iff_eq] at v
  exact bit_zero k (v ▸ all)

end Panel

end Erdos151.Order67.Master.Region14
