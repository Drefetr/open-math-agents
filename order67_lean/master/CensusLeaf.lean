import order67_lean.master.CensusSat

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem permVal_lt16 (perm i : Nat) : permVal perm i < 16 := by
  unfold permVal
  have h : (perm >>> (4 * i) &&& 15) ≤ 15 := Nat.and_le_right
  omega

theorem permGood_spec {n perm : Nat} (h : permGood n perm = true) :
    (∀ i, i < n + 1 → permVal perm i < n + 1) ∧
    (∀ i j, i < n + 1 → j < n + 1 → permVal perm i = permVal perm j → i = j) ∧
    (∀ j, j < n + 1 → ∃ i, i < n + 1 ∧ permVal perm i = j) := by
  unfold permGood at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hsmall : ∀ i, i < n + 1 → permVal perm i < n + 1 := by
    intro i hi
    have hrow := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow.1
  have hinj : ∀ i j, i < n + 1 → j < n + 1 → permVal perm i = permVal perm j → i = j := by
    intro i j hi hj heq
    have hrow := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    have hcol := List.all_eq_true.mp hrow.2 j (List.mem_range.mpr hj)
    have hv : (permVal perm i == permVal perm j) = true := by simp [heq]
    rw [hv] at hcol
    have hbij : (i == j) = true := by simpa using hcol
    exact beq_iff_eq.mp hbij
  have honto : ∀ j, j < n + 1 → ∃ i, i < n + 1 ∧ permVal perm i = j := by
    intro j hj
    have hrow := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hrow
    exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp heq⟩
  exact ⟨hsmall, hinj, honto⟩

theorem bitOf_testBit (k j : Nat) : (bitOf k).testBit j = decide (k = j) := by
  unfold bitOf
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem imgAux_testBit (perm m t j : Nat) :
    (imgAux perm m t).testBit j = true ↔
      ∃ i, i < t ∧ m.testBit i = true ∧ permVal perm i = j := by
  induction t with
  | zero => simp [imgAux]
  | succ t ih =>
    unfold imgAux
    by_cases hbit : (((m >>> t) &&& 1) == 1) = true
    · rw [if_pos hbit]
      have hmt : m.testBit t = true := by
        rw [← shift_and_one_eq_testBit]; exact hbit
      rw [Nat.testBit_or, Bool.or_eq_true, bitOf_testBit, ih]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (heq | ⟨i,hit,hmi,heqi⟩)
        · exact ⟨t, by omega, hmt, heq⟩
        · exact ⟨i, by omega, hmi, heqi⟩
      · rintro ⟨i,hit,hmi,heqi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hit with hlt | rfl
        · exact Or.inr ⟨i, hlt, hmi, heqi⟩
        · exact Or.inl heqi
    · have hmt : m.testBit t = false := by
        rw [← shift_and_one_eq_testBit]
        exact Bool.eq_false_iff.mpr hbit
      rw [if_neg hbit, ih]
      constructor
      · rintro ⟨i,hit,hmi,heqi⟩
        exact ⟨i, by omega, hmi, heqi⟩
      · rintro ⟨i,hit,hmi,heqi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hit with hlt | rfl
        · exact ⟨i, hlt, hmi, heqi⟩
        · exfalso; rw [hmt] at hmi; exact Bool.false_ne_true hmi

theorem img_testBit (perm m j : Nat) :
    (img perm m).testBit j = true ↔
      ∃ i, i < 16 ∧ m.testBit i = true ∧ permVal perm i = j :=
  imgAux_testBit perm m 16 j

theorem embStep_sound {im tr j : Nat} (h : embStep im tr = true)
    (hj : j < 14) (hb : im.testBit j = true) : tr.testBit j = true := by
  unfold embStep at h
  have hzero : (im &&& (16383 ^^^ tr)) = 0 := by
    simpa using h
  cases ht : tr.testBit j
  · exfalso
    have hfull : (16383 : Nat).testBit j = true := by
      have he : (16383 : Nat) = 2 ^ 14 - 1 := by decide
      rw [he, Nat.testBit_two_pow_sub_one]
      simp [hj]
    have hx : ((16383 ^^^ tr).testBit j) = true := by
      rw [Nat.testBit_xor, hfull, ht]
      rfl
    have hand : ((im &&& (16383 ^^^ tr)).testBit j) = true := by
      rw [Nat.testBit_and, hb, hx]
      rfl
    rw [hzero] at hand
    rw [Nat.zero_testBit] at hand
    exact Bool.false_ne_true hand
  · rfl

theorem embAux_sound {n S bitn t g perm : Nat} (hn : n ≤ 13)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hval : ∀ j, j < n + 1 → permVal perm j < 14)
    (hemb : embAux n S bitn t g perm (n + 1) = true) :
    ∀ i j, i < n + 1 → j < n + 1 → cadj n S bitn g i j = true →
      (rw t (permVal perm i)).testBit (permVal perm j) = true := by
  have part : ∀ k, k ≤ n + 1 → embAux n S bitn t g perm k = true →
      ∀ i, i < k → ∀ j, j < n + 1 → cadj n S bitn g i j = true →
        (rw t (permVal perm i)).testBit (permVal perm j) = true := by
    intro k hk he
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      unfold embAux at he
      simp only [Bool.and_eq_true] at he
      obtain ⟨hstep, hprev⟩ := he
      have hk' : k ≤ n + 1 := by omega
      have hkn : k ≤ n := by omega
      intro i hi j hj hcj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | heq
      · exact ih hk' hprev i hilt j hj hcj
      · subst i
        have hcrow : (crow n S bitn g k).testBit j = true := by
          rw [crow_testBit (by omega) hkn (by omega) hSlt hbitn hrow]
          exact hcj
        have himg : (img perm (crow n S bitn g k)).testBit (permVal perm j) = true := by
          rw [img_testBit]
          exact ⟨j, by omega, hcrow, rfl⟩
        exact embStep_sound hstep (hval j hj) himg
  intro i j hi hj hcj
  exact part (n + 1) (Nat.le_refl _) hemb i hi j hj hcj

theorem goodCheck_label {n S bitn r p0 p1 p2 g : Nat} {children : List Nat}
    (Z : Graph (Fin (n + 1))) (hn : n ≤ 13)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    (hgood : goodCheck n S bitn children g r p0 p1 p2 = true) :
    Nonempty (Label Z (toRows (children.getD r 0))) := by
  let perm := p0 + p1 * 1048576 + p2 * 1099511627776
  unfold goodCheck at hgood
  simp only [Bool.and_eq_true] at hgood
  obtain ⟨⟨⟨hr, htf⟩, hemb⟩, hperm⟩ := hgood
  change permGood n perm = true at hperm
  obtain ⟨hsmall, hinj, honto⟩ := permGood_spec hperm
  let valF : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨permVal perm i.val, hsmall i.val i.isLt⟩
  have hinjF : ∀ i j, valF i = valF j → i = j := by
    intro i j e
    have ev : permVal perm i.val = permVal perm j.val := congrArg Fin.val e
    exact Fin.ext (hinj i.val j.val i.isLt j.isLt ev)
  have hontoF : ∀ j, ∃ i, valF i = j := by
    intro j
    obtain ⟨i, hi, heq⟩ := honto j.val j.isLt
    exact ⟨⟨i, hi⟩, Fin.ext heq⟩
  let invF : Fin (n + 1) → Fin (n + 1) := fun j => Classical.choose (hontoF j)
  have invF_spec : ∀ j, valF (invF j) = j := fun j => Classical.choose_spec (hontoF j)
  have valF_inv : ∀ i, invF (valF i) = i := by
    intro i
    apply hinjF
    rw [invF_spec]
  have hval : ∀ j, j < n + 1 → permVal perm j < 14 := by
    intro j hj
    have hb : permVal perm j < n + 1 := hsmall j hj
    omega
  have hadj : ∀ i j, Z.adj (invF i) (invF j) →
      (row (toRows (children.getD r 0)) i.val).testBit j.val = true := by
    intro i j e
    have hc := hsub (invF i) (invF j) e
    have hbit := embAux_sound hn hSlt hbitn hrow hval hemb
      (invF i).val (invF j).val (invF i).isLt (invF j).isLt hc
    have hi14 : i.val < 14 := by
      have := i.isLt
      omega
    rw [row_toRows _ _ hi14]
    have hpi : permVal perm (invF i).val = i.val := by
      exact congrArg Fin.val (invF_spec i)
    have hpj : permVal perm (invF j).val = j.val := by
      exact congrArg Fin.val (invF_spec j)
    simpa [hpi, hpj] using hbit
  refine ⟨⟨invF, ?_, ?_, hadj⟩⟩
  · intro i j e
    have h := congrArg valF e
    rw [invF_spec, invF_spec] at h
    exact h
  · intro i
    refine ⟨valF i, ?_⟩
    exact valF_inv i

end Erdos151.Order67.Master.Region14
