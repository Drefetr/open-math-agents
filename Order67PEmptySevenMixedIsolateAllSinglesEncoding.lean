import Mathlib.Tactic

/-! Encoding a symmetric six-center relation by its fifteen upper-triangular bits. -/

namespace Erdos151.Order67.ThirteenHighThirteen

def centerEdge (mask i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  a != b && mask.testBit (b * (b - 1) / 2 + a)

private def encodeBits (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if bits n then 2 ^ n else 0) ||| encodeBits bits n

private theorem encodeBits_lt (bits : Nat → Bool) (n : Nat) : encodeBits bits n < 2 ^ n := by
  induction n with
  | zero => simp [encodeBits]
  | succ n ih =>
    rw [encodeBits]
    apply Nat.or_lt_two_pow
    · split <;> rw [Nat.pow_succ] <;> have := Nat.two_pow_pos n <;> omega
    · rw [Nat.pow_succ]
      omega

private theorem encodeBits_test (bits : Nat → Bool) {n i : Nat} (hi : i < n) :
    (encodeBits bits n).testBit i = bits i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [encodeBits, Nat.testBit_or]
    by_cases he : i = n
    · subst i
      rw [Nat.testBit_lt_two_pow (encodeBits_lt bits n)]
      cases bits n <;> simp
    · have hi' : i < n := by omega
      rw [ih hi']
      cases bits n <;> simp [Ne.symm he]

private def centerBits (edge : Fin 6 → Fin 6 → Bool) : Nat → Bool
  | 0 => edge 0 1
  | 1 => edge 0 2
  | 2 => edge 1 2
  | 3 => edge 0 3
  | 4 => edge 1 3
  | 5 => edge 2 3
  | 6 => edge 0 4
  | 7 => edge 1 4
  | 8 => edge 2 4
  | 9 => edge 3 4
  | 10 => edge 0 5
  | 11 => edge 1 5
  | 12 => edge 2 5
  | 13 => edge 3 5
  | 14 => edge 4 5
  | _ => false

theorem encode_six_center_edges (edge : Fin 6 → Fin 6 → Bool)
    (hs : ∀ i j, edge i j = edge j i) (hd : ∀ i, edge i i = false) :
    ∃ mask < 32768, ∀ i j : Fin 6, centerEdge mask i.val j.val = edge i j := by
  let bits := centerBits edge
  let mask := encodeBits bits 15
  have hm := encodeBits_lt bits 15
  have hb (i : Nat) (hi : i < 15) : mask.testBit i = bits i := encodeBits_test bits hi
  refine ⟨mask,hm,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centerEdge, hd, -Nat.testBit_zero] <;>
    rw [hb _ (by decide)] <;>
    simp [bits, centerBits] <;> exact hs _ _

#print axioms encode_six_center_edges
end Erdos151.Order67.ThirteenHighThirteen
