import order67_lean.master.PrivFourPack

/-! Disjoint address spaces for the edge relation and the extra indicators. -/
namespace Erdos151.Order67.Master.Priv.Four
open Reduction Exterior41 Private41
open scoped Classical

theorem start_step (i : Nat) : start (i+1) = start i + i := by
  have e : (i+1)*i = i*(i-1) + 2*i := by
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.succ_sub_one,Nat.mul_comm (i+1+1) (i+1),Nat.mul_add,Nat.mul_add,
        Nat.mul_one]
      omega
  unfold start
  rw [Nat.add_sub_cancel,e]
  omega

theorem monotone {i j : Nat} (le : i ≤ j) : start i ≤ start j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start_step];omega

theorem boundPair {a b : Nat} (ab : a < b) (hb : b < 22) : pair a b < 231 := by
  have h := monotone (i := b+1) (j := 22) hb
  rw [start_step,show start 22 = 231 by decide] at h
  unfold pair
  rw [Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab)]
  omega

theorem unique {a b i j : Nat} (ab : a < b) (ij : i < j) (e : pair a b = pair i j) :
    a = i ∧ b = j := by
  unfold pair at e
  rw [Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab),
    Nat.max_eq_right (Nat.le_of_lt ij),Nat.min_eq_left (Nat.le_of_lt ij)] at e
  rcases Nat.lt_trichotomy b j with lt|rfl|gt
  · have h := monotone (i := b+1) (j := j) lt
    rw [start_step] at h
    omega
  · omega
  · have h := monotone (i := j+1) (j := b) gt
    rw [start_step] at h
    omega

noncomputable def positive (M : Host) (D : V → Set67) (u r : Nat → V) (q : Nat → Nat → V)
    (i : Nat) := if i < 231 then
    decide (∃ a b, a < b ∧ b < 22 ∧ pair a b = i ∧
      M.adj (vertex u q a) (vertex u q b))
  else heavy M D u (r ((i-231)/6)) ((i-231)%6)

noncomputable def value (M : Host) (D : V → Set67) (u r : Nat → V) (q : Nat → Nat → V)
    (i : Nat) := positive M D u r q (i%256) ^^ i.testBit 8

variable {M : Host} {A W I : Set67} {D : V → Set67} {u r : Nat → V} {q : Nat → Nat → V}
  {a b : Nat}

theorem neg (i : Nat) : value M D u r q (flip i) = !value M D u r q i := by
  have h : (i ^^^ 256) % 256 = i % 256 := by
    rw [show 256 = 2^8 from rfl,Nat.xor_mod_two_pow]
    simp
  simp only [value,flip,h,Nat.testBit_xor,show (256 : Nat).testBit 8 = true from rfl]
  simp

theorem pos {i} (hi : i < 256) : value M D u r q i = positive M D u r q i := by
  simp [value,Nat.mod_eq_of_lt hi,Nat.testBit_lt_two_pow (i := 8) hi]

theorem bitFlag (ha : a < 4) (hb : b < 6) :
    value M D u r q (flag a b) = heavy M D u (r a) b := by
  rw [pos (by unfold flag; omega)]
  simp [positive,flag,show ¬231 + 6*a+b < 231 by omega,show (231 + 6*a+b-231)/6 = a by omega,
    show (231 + 6*a+b-231)%6 = b by omega]

theorem pairLt (ab : a < b) (hb : b < 22) :
    value M D u r q (pair a b) = true ↔ M.adj (vertex u q a) (vertex u q b) := by
  have bound := boundPair ab hb
  rw [pos (by omega)]
  simp only [positive,if_pos bound,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,ij,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := unique ij ab e
    exact h
  · exact fun h => ⟨a,b,ab,hb,rfl,h⟩

theorem pairEdge (ha : a < 22) (hb : b < 22) (ne : a ≠ b) :
    value M D u r q (pair a b) = true ↔ M.adj (vertex u q a) (vertex u q b) := by
  by_cases lt : a < b
  · exact pairLt lt hb
  rw [show pair a b = pair b a by simp [pair,Nat.min_comm,Nat.max_comm],pairLt (by omega) ha]
  exact ⟨M.symm,M.symm⟩

theorem symbolEdge (ha : a < 22) (hb : b < 6) (ne : b ≠ a) :
    value M D u r q (symbol a b) = digit M u (vertex u q a) b := by
  apply Bool.eq_iff_iff.mpr
  simp [symbol,ha,pairEdge ha (show b < 22 by omega) (Ne.symm ne),baseVertex hb,digit]

theorem symbolW (ha : a < 6) (hb : b < 6) (ne : b ≠ a) :
    value M D u r q (symbol a b) = Lay.adj M u a b := by
  rw [symbolEdge (by omega) hb ne,baseVertex ha]
  rfl

theorem symbolQuad (la : 6 ≤ a) (ha : a < 22) (hb : b < 6) :
    value M D u r q (symbol a b) = digit M u (q (grp a) (idx a)) b := by
  rw [symbolEdge ha hb (by omega),rowVertex la]

theorem symbolMark (la : 22 ≤ a) (ha : a < 26) (hb : b < 6) :
    value M D u r q (symbol a b) = heavy M D u (r (a-22)) b := by
  rw [symbol,if_neg (Nat.not_lt.mpr la),bitFlag (by omega) hb]

end Erdos151.Order67.Master.Priv.Four
