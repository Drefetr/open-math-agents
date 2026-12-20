import order67_lean.master.LateCores

/-! Spanning subgraphs inherit every previously forced edge. A deletion
is impossible if it makes an eight-set triangle-free. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27
open scoped Classical

structure Order (D : Set67) where
  f : Pos → V
  inj : ∀ i j, f i = f j → i = j
  ran : ∀ v, D v ↔ ∃ i, f i = v

def Inside (G : Host) {D : Set67} (a : Order D) (r : Rows) :=
  ∀ i j, G.adj (a.f i) (a.f j) → bit (row r i.val) j

variable {G : Host} {D : Set67} {a : Order D} {m p : Nat} {r : Rows}

namespace Order
variable (a : Order D)

def set (m : Nat) : Set67 := fun v => ∃ i, bit m i ∧ a.f i = v

theorem sub (m : Nat) (x) (h : a.set m x) : D x := by
  obtain ⟨i,_,rfl⟩ := h
  exact (a.ran _).mpr ⟨i,rfl⟩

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

end Order

theorem Inside.tf (sub : Inside G a r) (h : free r m = true) : NoTriangle G (a.set m) := by
  rintro _ _ _ ⟨i,p,rfl⟩ ⟨j,q,rfl⟩ ⟨k,t,rfl⟩ ⟨x,y,z⟩
  have u := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have ij := (bit_and _ _ j).mpr ⟨q,sub _ _ x⟩
  have ik := (bit_and _ _ k).mpr ⟨t,sub _ _ (G.symm z)⟩
  have all := (bit_and _ _ k).mpr ⟨ik,sub _ _ y⟩
  unfold bit at p ij
  simp only [p,Bool.not_true,Bool.false_or] at u
  have v := List.all_eq_true.mp u j.val (List.mem_range.mpr j.isLt)
  simp only [ij,Bool.not_true,Bool.false_or,beq_iff_eq] at v
  exact bit_zero k (v ▸ all)

theorem Inside.seven (sub : Inside G a r) (b : BareFree G D) (c : SafeCap G D 7)
    (h : free r m = true) : pop m ≤ 7 := by
  rw [← a.number]
  exact c _ (a.sub m) ⟨fun i x j y k z => sub.tf h i j k x y z,
    fun _ x _ y => b _ _ (a.sub _ _ x) (a.sub _ _ y)⟩

def unset (r : Rows) (i j : Nat) := r.set i (cutPos (row r i) j)
def remove (r : Rows) (i j : Nat) := unset (unset r i j) j i

theorem unset_bit (r : Rows) (i j : Nat) (x y : Pos) :
    bit (row (unset r i j) x.val) y ↔
      bit (row r x.val) y ∧ ((x.val = i ∧ y.val = j) → False) := by
  unfold unset row
  rw [List.getElem?_set]
  by_cases e : i = x.val
  · subst i
    by_cases h : x.val < r.length
    · simp only [if_pos h,if_true,Option.getD_some]
      unfold bit cutPos Panel.except
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
      by_cases f : j = y.val
      · simp [f]
      simp [f,Ne.symm f]
    simp [h,bit_zero]
  simp [e,Ne.symm e]

theorem Inside.unset_one {i j : Pos} (sub : Inside G a r) (miss : ¬ G.adj (a.f i) (a.f j)) :
    Inside G a (unset r i.val j.val) := by
  intro x y e
  apply (unset_bit _ _ _ _ _).mpr
  refine ⟨sub x y e,?_⟩
  rintro ⟨x',y'⟩
  exact miss (Fin.ext x' ▸ Fin.ext y' ▸ e)

theorem Inside.remove {i j : Pos} (sub : Inside G a r) (miss : ¬ G.adj (a.f i) (a.f j)) :
    Inside G a (remove r i.val j.val) :=
  (sub.unset_one miss).unset_one (fun e => miss (G.symm e))

end Erdos151.Order67.Master.Region14
