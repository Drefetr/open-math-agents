import order67_lean.master.PrivLabel

/-! Normalize a mask obstruction by deleting the two missed endpoints. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical

structure Board (F : Host) (R N : Set67) (p q : V) (k : Nat) : Prop extends Seventeen.Masks F R N where
  left : R p
  right : R q
  edge : F.adj p q
  mp : into F N p = 0
  mq : into F N q = 0
  small : count (fun i => N i ∧ into F R i = 3) = k
  limit : edges (cut F R) ≤ 19 + (k : Int)

variable {F : Host} {R N : Set67} {x y p q : V} {k : Nat}
def core (R : Set67) (p q : V) : Set67 := fun v => R v ∧ v ≠ p ∧ v ≠ q

theorem off (h : into F N x = 0) (ny : N y) : ¬ F.adj y x := by
  intro e
  have l : count (fun z => z = y) ≤ into F N x :=
    count_mono fun _ eq => eq.symm ▸ (show N y ∧ F.adj x y from ⟨ny,F.symm e⟩)
  rw [count_singleton] at l
  omega

theorem splitOne (S : Set67) (x : V) :
    count S = count (fun y => S y ∧ y ≠ x) + (if S x then 1 else 0) := by
  split
  · rename_i a
    have l := count_disjoint_le (S := fun y => S y ∧ y ≠ x) (T := fun y => y = x)
      (U := S) (fun _ h => h.1) (fun _ e => e.symm ▸ a) (fun _ h => h.2)
    have h := count_cover_le (S := fun y => S y ∧ y ≠ x) (T := fun y => y = x)
      (U := S) (fun y h => (Classical.em (y = x)).symm.imp_left fun n => ⟨h,n⟩)
    rw [count_singleton] at l h
    omega
  · rename_i a
    have eq : (fun y => S y ∧ y ≠ x) = S :=
      funext fun y => propext ⟨And.left,fun hy => ⟨hy,fun e => a (e ▸ hy)⟩⟩
    rw [eq,Nat.add_zero]

namespace Board
variable (b : Board F R N p q k)
include b

theorem pair (rx : R x) (ry : R y) (hx : into F N x = 0) (hy : into F N y = 0)
    (ne : x ≠ y) : F.adj x y := by
  apply Classical.byContradiction
  intro non
  let S := fun z => z = x ∨ z = y
  have sub : ∀ z, S z → R z := fun _ h => h.elim
    (fun e => e.symm ▸ rx) (fun e => e.symm ▸ ry)
  have ind : Independent F S := by
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact F.loopless _
    · exact non
    · exact fun e => non (F.symm e)
    · exact F.loopless _
  have h := b.touch S sub ind
  have z : count (fun i => N i ∧ ∃ v, S v ∧ F.adj i v) = 0 := by
    apply count_empty
    rintro i ⟨ni,v,(rfl|rfl),e⟩
    · exact off hx ni e
    · exact off hy ni e
  rw [z] at h
  have l := count_lt (S := fun z => z = x) (T := S) (fun _ w => .inl w)
    (v := y) (.inr rfl) (Ne.symm ne)
  rw [count_singleton] at l
  omega

theorem minimum (rx : R x) : 3 ≤ into F R x := by
  have := degree4 b.tf b.alpha rx
  have := b.baseSize
  omega

theorem multiplicity (cx : core R p q x) : 1 ≤ into F N x ∧ into F N x ≤ 2 := by
  have := b.minimum cx.1
  have := b.column x cx.1
  by_cases zero : into F N x = 0
  · exact (b.tf x p q ⟨b.pair cx.1 b.left zero b.mp cx.2.1,b.edge,
      b.pair b.right cx.1 b.mq zero (Ne.symm cx.2.2)⟩).elim
  omega

theorem endpoint (rx : R x) (miss : into F N x = 0) : into F R x = 4 := by
  have := degree_top b.tf b.alpha x
  have := b.column x rx
  omega

theorem neq : p ≠ q := by
  intro e
  exact F.loopless q (e ▸ b.edge)

theorem split (P : V → Prop) : count (fun y => R y ∧ P y) =
    count (fun y => core R p q y ∧ P y) + (if P p then 1 else 0) +
      (if P q then 1 else 0) := by
  rw [splitOne _ q,splitOne _ p]
  have eq : (fun y => ((R y ∧ P y) ∧ y ≠ q) ∧ y ≠ p) =
      (fun y => core R p q y ∧ P y) :=
    funext fun y => propext
      ⟨fun h => ⟨⟨h.1.1.1,h.2,h.1.2⟩,h.1.1.2⟩,
       fun h => ⟨⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,h.1.2.1⟩⟩
  rw [eq]
  simp [b.left,b.right,b.neq]

theorem length : count (core R p q) = 10 := by
  have t := b.split (fun _ => True)
  simp [b.baseSize] at t
  omega

theorem pop (x : V) : into F R x = into F (core R p q) x +
    (if F.adj p x then 1 else 0) + (if F.adj q x then 1 else 0) := by
  rw [show F.adj p x = F.adj x p from propext ⟨F.symm,F.symm⟩,
    show F.adj q x = F.adj x q from propext ⟨F.symm,F.symm⟩]
  exact b.split (F.adj x)

theorem row_size (nx : N x) : into F (core R p q) x = into F R x := by
  have h := b.split (F.adj x)
  simp [off b.mp nx,off b.mq nx] at h
  exact h.symm

theorem high : count (fun v => core R p q v ∧ into F R v = 4) ≤ 2 * k := by
  have h := sumIntoPlus (F := F) (W := R) (k := 3) (fun _ x => b.minimum x)
    R (fun v => R v ∧ into F R v = 4)
    (fun _ a => a) (fun _ a => a.1) (fun _ a => by rw [a.2]; decide)
  rw [countIntoSum,b.baseSize,b.split (fun v => into F R v = 4)] at h
  simp [b.endpoint b.left b.mp,b.endpoint b.right b.mq] at h
  have := b.limit
  omega

end Board
end Erdos151.Order67.Master.Priv
