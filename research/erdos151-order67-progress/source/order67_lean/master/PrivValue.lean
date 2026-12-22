import order67_lean.master.PrivSort

/-! Interpretation of signed literals on a sorted graph. -/
namespace Erdos151.Order67.Master.Priv
open Reduction Exterior41 Private41
open scoped Classical
def signed (f : Nat → Nat → Bool) (t : Nat) :=
  f ((t % 256) / 16) (t % 16) ^^ t.testBit 8

theorem signed_neg (f) (t) : signed f (flip t) = !signed f t := by
  have h : (t ^^^ 256) % 256 = t % 256 := by
    rw [show 256 = 2^8 from rfl,Nat.xor_mod_two_pow]
    simp
  have d : (t ^^^ 256) % 16 = t % 16 := by
    rw [show 16 = 2^4 from rfl,Nat.xor_mod_two_pow]
    simp
  simp only [signed,flip,h,d,Nat.testBit_xor,show (256 : Nat).testBit 8 = true from rfl]
  simp

theorem signed_atom (f) {i j : Nat} (ij : i ≤ j) (hj : j < 16) :
    signed f (atom i j) = f i j := by
  have e : atom i j = 16 * i + j := by simp [atom,Nat.min_eq_left ij,Nat.max_eq_right ij]
  have h : atom i j < 256 := by omega
  have l : (atom i j % 256) / 16 = i := by omega
  have r : atom i j % 16 = j := by omega
  simp only [signed,l,r,Nat.testBit_lt_two_pow (i := 8) h,Bool.xor_false]

def node (g n : Nat → V) (i : Nat) := if i < 10 then g i else n (i-10)
noncomputable def value (F : Host) (R : Set67) (g n : Nat → V) :=
  signed (fun a b => if a = b then decide (into F R (g a) = 4)
    else decide (F.adj (node g n a) (node g n b)))

variable {F : Host} {R N : Set67} {p q : V} {k i j : Nat} {g n : Nat → V}

theorem diag (hi : i < 10) : value F R g n (atom i i) = true ↔ into F R (g i) = 4 := by
  simp [value,signed_atom _ (Nat.le_refl i) (by omega)]

theorem link (lt : i < j) (hj : j < 14) :
    value F R g n (atom i j) = true ↔ F.adj (node g n i) (node g n j) := by
  simp [value,signed_atom _ (Nat.le_of_lt lt) (show j < 16 by omega),Nat.ne_of_lt lt]

theorem linked (hi : i < 10) (hj : j < 10) (ne : i ≠ j) :
    value F R g n (atom i j) = true ↔ F.adj (g i) (g j) := by
  by_cases lt : i < j
  · simpa [node,hi,hj] using link (F := F) (R := R) (g := g) (n := n) lt (by omega)
  rw [show atom i j = atom j i by simp [atom,Nat.min_comm,Nat.max_comm]]
  have h := link (F := F) (R := R) (g := g) (n := n) (i := j) (j := i) (by omega) (by omega)
  simp [node,hi,hj] at h
  exact h.trans ⟨F.symm,F.symm⟩

theorem contact (hi : i < 10) (hj : j < 4) :
    value F R g n (atom i (10+j)) = true ↔ F.adj (g i) (n j) := by
  have h := link (F := F) (R := R) (g := g) (n := n) (i := i) (j := 10+j) (by omega) (by omega)
  simpa [node,hi,show ¬10+j < 10 by omega] using h

theorem dig (hi : i < 10) (hj : j < 4) :
    value F R g n (atom i (10+j)) = digit F n (g i) j := by
  apply Bool.eq_iff_iff.mpr
  simp only [digit,decide_eq_true_eq,contact hi hj]

theorem lex4 {f d : Nat → Bool} (h : bin f ≤ bin d) (hi : i < 4)
    (fi : f i = true) (di : d i = false) : ∃ j, j < i ∧ f j = false ∧ d j = true := by
  apply Classical.byContradiction
  intro no
  have low (j : Nat) (lt : j < i) : (d j).toNat ≤ (f j).toNat := by
    cases hd : d j <;> cases hf : f j
    · decide
    · decide
    · exact (no ⟨j,lt,hf,hd⟩).elim
    · decide
  have zero := low 0
  have one := low 1
  have two := low 2
  have := Bool.toNat_le (d 1)
  have := Bool.toNat_le (d 2)
  have := Bool.toNat_le (d 3)
  unfold bin at h
  have r : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases r with rfl|rfl|rfl|rfl <;> simp [fi,di] at h <;> omega

namespace Sorted
variable (b : Sorted F R N p q k g n)
include b

theorem ordered (fit : Fits i j) (r : Nat) (hr : r < 4) : Weak (value F R g n) i j r := by
  have hi : i < 10 := Nat.lt_trans fit.1 fit.2.1
  have hj := fit.2.1
  unfold Weak
  rw [dig hi hr,dig hj hr]
  intro fi di
  obtain ⟨t,l,a,d⟩ := lex4 (b.sorted i j fit) hr fi di
  have ht : t < 4 := Nat.lt_trans l hr
  exact ⟨t,l,by rwa [dig hi ht],by rwa [dig hj ht]⟩

theorem west (hi : i < 10) : F.adj p (g i) ↔ side i = 0 := by
  rw [← group0 (q := q),b.sides i hi]
theorem east (hi : i < 10) : F.adj q (g i) ↔ side i = 1 := by
  rw [← group1 b.tf b.edge,b.sides i hi]

theorem apart (fit : Fits i j) (lt : j < 6) : value F R g n (atom i j) = false := by
  have hi : i < 10 := Nat.lt_trans fit.1 fit.2.1
  have hj := fit.2.1
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [linked hi hj (Nat.ne_of_lt fit.1)]
  intro e
  have r : side j = 0 ∨ side j = 1 := by unfold side; rw [if_pos lt]; split <;> simp
  rcases r with z|z
  · exact b.tf p _ _ ⟨(b.west hi).mpr (fit.2.2.trans z),e,F.symm ((b.west hj).mpr z)⟩
  · exact b.tf q _ _ ⟨(b.east hi).mpr (fit.2.2.trans z),e,F.symm ((b.east hj).mpr z)⟩
end Sorted
end Erdos151.Order67.Master.Priv
