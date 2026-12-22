import order67_lean.master.CensusWalkProof

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem entriesAux_zero_eq (n : Nat) (children : List Nat) (P : Nat)
    (st : Cursor) (acc : Nat) :
    entriesAux n children P 0 st acc = (false, st, acc) := rfl

theorem entriesAux_succ_eq (n : Nat) (children : List Nat) (P fuel : Nat)
    (st : Cursor) (acc : Nat) :
    entriesAux n children P (fuel + 1) st acc =
      (if st.rem = 0 then
        (if acc = needBits n P then (true, st, acc) else (false, st, acc))
      else
        let (S, st1) := nextTok st
        let (b, st2) := walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0
        if b then entriesAux n children P fuel st2 (acc ||| (2 ^ S))
        else (false, st2, acc)) := rfl

theorem entriesAux_acc_eq (n : Nat) (children : List Nat) (P : Nat) :
    ∀ fuel st acc,
      (entriesAux n children P fuel st acc).1 = true →
      (entriesAux n children P fuel st acc).2.2 = needBits n P := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h
    rw [entriesAux_zero_eq] at h
    exact (Bool.false_ne_true h).elim
  | succ fuel ih =>
    intro st acc h
    rw [entriesAux_succ_eq] at h ⊢
    by_cases hrem : st.rem = 0
    · rw [if_pos hrem] at h ⊢
      by_cases heq : acc = needBits n P
      · rw [if_pos heq] at h ⊢
        change acc = needBits n P
        exact heq
      · rw [if_neg heq] at h
        exact (Bool.false_ne_true h).elim
    · rw [if_neg hrem] at h ⊢
      generalize htok : nextTok st = p at h ⊢
      cases p with
      | mk S st1 =>
        dsimp only at h ⊢
        generalize hw : walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0 = q at h ⊢
        cases q with
        | mk b st2 =>
          dsimp only at h ⊢
          by_cases hb : b = true
          · simp only [hb, if_true] at h ⊢
            exact ih st2 (acc ||| (2 ^ S)) h
          · simp only [hb, if_false] at h
            exact (Bool.false_ne_true h).elim

theorem entriesAux_find (n : Nat) (children : List Nat) (P S : Nat) :
    ∀ fuel st acc,
      (entriesAux n children P fuel st acc).1 = true →
      (entriesAux n children P fuel st acc).2.2.testBit S = true →
      acc.testBit S = false →
      ∃ stX stY, nextTok stX = (S, stY) ∧
        (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc h
    rw [entriesAux_zero_eq] at h
    exact (Bool.false_ne_true h).elim
  | succ fuel ih =>
    intro st acc h hfinal hzero
    rw [entriesAux_succ_eq] at h hfinal
    by_cases hrem : st.rem = 0
    · rw [if_pos hrem] at h hfinal
      by_cases heq : acc = needBits n P
      · rw [if_pos heq] at hfinal
        change acc.testBit S = true at hfinal
        rw [hzero] at hfinal
        exact (Bool.false_ne_true hfinal).elim
      · rw [if_neg heq] at h
        exact (Bool.false_ne_true h).elim
    · rw [if_neg hrem] at h hfinal
      generalize htok : nextTok st = p at h hfinal
      cases p with
      | mk mask st1 =>
        dsimp only at h hfinal
        generalize hw : walk n mask (2 ^ n) (popOf mask) children 4096 st1 P 0 0 = q at h hfinal
        cases q with
        | mk b st2 =>
          dsimp only at h hfinal
          by_cases hb : b = true
          · simp only [hb, if_true] at h hfinal
            by_cases hmask : mask = S
            · subst mask
              have hwtrue : (walk n S (2 ^ n) (popOf S) children 4096 st1 P 0 0).1 = true := by
                rw [hw]
                simpa using hb
              exact ⟨st, st1, htok, hwtrue⟩
            · have hbit0 : (2 ^ mask).testBit S = false := by
                rw [Nat.testBit_two_pow]
                simp [hmask]
              have hacc' : (acc ||| (2 ^ mask)).testBit S = false := by
                rw [Nat.testBit_or, hzero, hbit0]
                rfl
              exact ih st2 (acc ||| (2 ^ mask)) h hfinal hacc'
          · simp only [hb, if_false] at h
            exact (Bool.false_ne_true h).elim

theorem entries_finds {n : Nat} {children : List Nat} {chunks : List Nat}
    {cnt P S : Nat}
    (he : entries n children chunks cnt P = true)
    (hS : (needBits n P).testBit S = true) :
    ∃ stX stY, nextTok stX = (S, stY) ∧
      (walk n S (2 ^ n) (popOf S) children 4096 stY P 0 0).1 = true := by
  unfold entries at he
  let st0 : Cursor := { cur := 0, left := 0, rem := cnt, chunks := chunks }
  have hacc := entriesAux_acc_eq n children P 1000000 st0 0 he
  have hfinal : (entriesAux n children P 1000000 st0 0).2.2.testBit S = true := by
    rw [hacc]
    exact hS
  have hzero : (0 : Nat).testBit S = false := Nat.zero_testBit S
  exact entriesAux_find n children P S 1000000 st0 0 he hfinal hzero

end Erdos151.Order67.Master.Region14
