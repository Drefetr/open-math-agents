import order67_lean.histogram27.Row
import order67_lean.histogram27.Mantel

/-! The two degree tests for a union of classes. The selected rows here
are comparison neighbourhoods. Neither test uses an ambient root row. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

def Row.rev (m : Row) : Row := ⟨1-m.a,1-m.b,1-m.c,1-m.d⟩
def Row.mask (m : Row) : Prop := m.a ≤ 1 ∧ m.b ≤ 1 ∧ m.c ≤ 1 ∧ m.d ≤ 1
def Row.mul (l m : Row) : Row := ⟨l.a*m.a,l.b*m.b,l.c*m.c,l.d*m.d⟩

def nbr (F : Host) (P : Set67) (x : V) : Set67 := fun y => P y ∧ F.adj x y

variable {F : Host} {P : Set67} {k : V → Nat} {m lo hi : Row}

theorem dot_total (small : ∀ x, P x → k x ≤ 3) (w : Row) :
    ((hist k P).dot w : Int) = total (fun x => keep (P x) (w.get (k x) : Int)) := by
  simp only [hist,Row.dot,Int.natCast_add,Int.natCast_mul,← total_keep,← total_add]
  apply total_congr
  intro x
  by_cases h : P x
  · have := small x h
    have cases : k x = 0 ∨ k x = 1 ∨ k x = 2 ∨ k x = 3 := by omega
    rcases cases with e|e|e|e <;> simp [keep,bin,h,e,Row.get]
  · simp [keep,bin,h]

private theorem bit (mask : m.mask) (i : Nat) : m.get i = 0 ∨ m.get i = 1 := by
  unfold Row.mask at mask
  unfold Row.get
  split <;> (try split) <;> (try split) <;> omega

private theorem rev_get (i : Nat) : m.rev.get i = 1 - m.get i := by
  simp only [Row.rev,Row.get]
  split <;> (try split) <;> (try split) <;> rfl

private theorem mul_get (i : Nat) : (lo.mul m).get i = lo.get i * m.get i := by
  simp only [Row.mul,Row.get]
  split <;> (try split) <;> (try split) <;> rfl

private def side (P : Set67) (k : V → Nat) (m : Row) : Set67 :=
  fun x => P x ∧ m.get (k x) = 1

private theorem dot_mask (small : ∀ x, P x → k x ≤ 3) (mask : m.mask) :
    ((hist k P).dot m : Int) = (count (side P k m) : Int) := by
  rw [dot_total small,← indicator]
  apply total_congr
  intro x
  rcases bit mask (k x) with e|e <;> by_cases hx : P x <;> simp [keep,side,hx,e]

private theorem dot_mul_mask (small : ∀ x, P x → k x ≤ 3) (mask : m.mask) (w : Row) :
    ((hist k P).dot (w.mul m) : Int) =
      total (fun x => keep (side P k m x) (w.get (k x) : Int)) := by
  rw [dot_total small]
  apply total_congr
  intro x
  rcases bit mask (k x) with e|e <;> by_cases hx : P x <;> simp [keep,side,hx,mul_get,e]

private theorem nbr_mask (small : ∀ x, P x → k x ≤ 3) (mask : m.mask) (x : V) :
    ((hist k (nbr F P x)).dot m : Int) = (into F (side P k m) x : Int) := by
  rw [dot_mask (P := nbr F P x) (fun _ h => small _ h.1) mask]
  unfold into
  have eq : side (nbr F P x) k m = (fun y => side P k m y ∧ F.adj x y) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq]

theorem internal (tf : ∀ i j k, ¬ Tri F i j k) (small : ∀ x, P x → k x ≤ 3)
    (mask : m.mask)
    (bound : ∀ x, P x → lo.get (k x) ≤ (hist k (nbr F P x)).dot m ∧
      (m.get (k x) = 0 → lo.get (k x) = 0)) :
    2 * (hist k P).dot lo ≤ (hist k P).dot m * (hist k P).dot m := by
  have low : ((hist k P).dot lo : Int) ≤ mass F (side P k m) (side P k m) := by
    rw [dot_total small]
    apply total_le
    intro x
    by_cases hx : P x
    · rcases bit mask (k x) with e|e
      · simp [keep,side,hx,e,(bound x hx).2 e]
      · have b := Int.ofNat_le.mpr (bound x hx).1
        rw [nbr_mask small mask] at b
        simpa [keep,side,hx,e] using b
    · simp [keep,side,hx]
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,dot_mask small mask]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left low (by decide)) (mantel tf _)

theorem crossing (small : ∀ x, P x → k x ≤ 3) (mask : m.mask)
    (bound : ∀ x, P x → (m.get (k x) = 1 → lo.get (k x) ≤ (hist k (nbr F P x)).dot m.rev) ∧
      (m.get (k x) = 0 → (hist k (nbr F P x)).dot m ≤ hi.get (k x))) :
    (hist k P).dot (lo.mul m) ≤ (hist k P).dot (hi.mul m.rev) := by
  have rev_mask : m.rev.mask := by
    simp only [Row.mask,Row.rev]
    omega
  apply Int.ofNat_le.mp
  rw [dot_mul_mask small mask,dot_mul_mask small rev_mask]
  apply Int.le_trans (b := mass F (side P k m) (side P k m.rev))
  · apply total_le
    intro x
    by_cases hx : side P k m x
    · have b := Int.ofNat_le.mpr ((bound x hx.1).1 hx.2)
      rw [nbr_mask small rev_mask] at b
      simpa [keep,hx] using b
    · simp [keep,hx]
  · rw [mass_symm]
    apply total_le
    intro x
    by_cases hx : side P k m.rev x
    · have e := hx.2
      rw [rev_get] at e
      have b := Int.ofNat_le.mpr ((bound x hx.1).2 (by omega))
      rw [nbr_mask small mask] at b
      simpa [keep,hx] using b
    · simp [keep,hx]

end Erdos151.Order67.Weighted27
