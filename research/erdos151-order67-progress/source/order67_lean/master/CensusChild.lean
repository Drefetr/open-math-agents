import order67_lean.master.CensusBits

/-! Semantics of the packed parent graph after adjoining the new vertex with
neighbourhood `S`. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem testBit_lt_of_lt_two_pow {x i k : Nat} (hx : x < 2 ^ k)
    (hbit : x.testBit i = true) : i < k := by
  apply Classical.byContradiction
  intro hi
  have hik : k ≤ i := by omega
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hik
  have hx' : x < 2 ^ i := Nat.lt_of_lt_of_le hx hpow
  have hf : x.testBit i = false := Nat.testBit_lt_two_pow hx'
  rw [hbit] at hf
  exact Bool.false_ne_true hf.symm

theorem and_ne_zero_iff {x y : Nat} :
    (x &&& y) ≠ 0 ↔ ∃ j, x.testBit j = true ∧ y.testBit j = true := by
  constructor
  · intro hnz
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hnz
    rw [Nat.testBit_and] at hj
    simp only [Bool.and_eq_true] at hj
    exact ⟨j, hj.1, hj.2⟩
  · rintro ⟨j, hx, hy⟩ hzero
    have hbit : (x &&& y).testBit j = true := by
      rw [Nat.testBit_and, hx, hy]; rfl
    rw [hzero] at hbit
    rw [Nat.zero_testBit] at hbit
    exact Bool.false_ne_true hbit

theorem crow_lt {n S bitn g i : Nat} (hi : i ≤ n) (hSlt : S < 2 ^ n)
    (hbitn : bitn = 2 ^ n) (hrow : ∀ i, i < n → rw g i < 2 ^ n) :
    crow n S bitn g i < 2 ^ (n + 1) := by
  unfold crow
  have hp : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases hin : i = n
  · simp only [hin, if_true]
    exact Nat.lt_trans hSlt hp
  · simp only [hin, if_false]
    have hi' : i < n := by omega
    have hri := hrow i hi'
    have hri' : rw g i < 2 ^ (n + 1) := Nat.lt_trans hri hp
    have hbr : (if ((S >>> i) &&& 1) == 1 then bitn else 0) < 2 ^ (n + 1) := by
      by_cases hs : (((S >>> i) &&& 1) == 1) = true
      · rw [if_pos hs, hbitn]; exact hp
      · rw [if_neg hs]
        have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
        omega
    exact Nat.or_lt_two_pow hri' hbr

theorem crow_testBit {n S bitn g i j : Nat} (hn : n ≤ 14) (hi : i ≤ n) (hj : j ≤ n)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n) :
    (crow n S bitn g i).testBit j = cadj n S bitn g i j := by
  unfold crow cadj
  by_cases hin : i = n
  · subst i
    by_cases hjn : j = n
    · subst j
      simp only [if_true]
      rw [Nat.testBit_lt_two_pow hSlt]
    · simp only [if_true, hjn, if_false]
      exact (shift_and_one_eq_testBit S j).symm
  · have hi' : i < n := by omega
    have hri := hrow i hi'
    by_cases hjn : j = n
    · subst j
      simp only [hin, if_false, if_true]
      rw [Nat.testBit_or]
      have hbitnbit : bitn.testBit n = true := by
        rw [hbitn, Nat.testBit_two_pow]
        simp
      have hri_false : (rw g i).testBit n = false := Nat.testBit_lt_two_pow hri
      by_cases hs : (((S >>> i) &&& 1) == 1) = true
      · rw [if_pos hs]
        simp only [hri_false, hbitnbit, Bool.false_or]
        exact hs.symm
      · rw [if_neg hs]
        simp only [hri_false, Nat.zero_testBit, Bool.false_or]
        exact (Bool.eq_false_iff.mpr hs).symm
    · have hj' : j < n := by omega
      simp only [hin, hjn, if_false]
      rw [Nat.testBit_or]
      have hbitn_false : bitn.testBit j = false := by
        rw [hbitn, Nat.testBit_two_pow_of_ne]
        omega
      have hEq : (rw g i).testBit j = ad g i j := (ad_rw g i j (by omega)).symm
      by_cases hs : (((S >>> i) &&& 1) == 1) = true
      · rw [if_pos hs]
        simp [hEq, hbitn_false]
      · rw [if_neg hs]
        simp [hEq]

theorem hasEdgeAux_spec (n S bitn g m k : Nat) (hn : n ≤ 14) (hk : k ≤ n + 1)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n) (hm : m < 2 ^ (n + 1)) :
    hasEdgeAux n S bitn g m k = true ↔
      ∃ i, i < k ∧ m.testBit i = true ∧
        ∃ j, j < n + 1 ∧ m.testBit j = true ∧ cadj n S bitn g i j = true := by
  induction k with
  | zero => simp [hasEdgeAux]
  | succ k ih =>
    have hk' : k ≤ n + 1 := by omega
    have ih' := ih hk'
    have hkn : k ≤ n := by omega
    unfold hasEdgeAux
    by_cases hcond : ((((m >>> k) &&& 1) == 1) && ((m &&& crow n S bitn g k) != 0)) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true] at hcond
      have hmk : m.testBit k = true := by
        rw [← shift_and_one_eq_testBit]
        exact hcond.1
      have hne : (m &&& crow n S bitn g k) ≠ 0 := by
        simpa using hcond.2
      obtain ⟨j, hmj, hcj⟩ := (and_ne_zero_iff).mp hne
      have hmlt : (m &&& crow n S bitn g k) < 2 ^ (n + 1) := by
        have hle : (m &&& crow n S bitn g k) ≤ m := Nat.and_le_left
        exact Nat.lt_of_le_of_lt hle hm
      have hmaskbit : (m &&& crow n S bitn g k).testBit j = true := by
        rw [Nat.testBit_and]
        simp [hmj, hcj]
      have hjn : j < n + 1 := testBit_lt_of_lt_two_pow hmlt hmaskbit
      have hcj' : cadj n S bitn g k j = true := by
        rw [← crow_testBit hn hkn (by omega) hSlt hbitn hrow]
        exact hcj
      constructor
      · intro _; exact ⟨k, by omega, hmk, j, hjn, hmj, hcj'⟩
      · intro _; rfl
    · rw [if_neg hcond]
      rw [ih']
      constructor
      · rintro ⟨i, hik, hmi, j, hjn, hmj, hij⟩
        exact ⟨i, by omega, hmi, j, hjn, hmj, hij⟩
      · rintro ⟨i, hik, hmi, j, hjn, hmj, hij⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
        · exact ⟨i, hlt, hmi, j, hjn, hmj, hij⟩
        · subst i
          exfalso
          apply hcond
          rw [Bool.and_eq_true]
          constructor
          · rw [shift_and_one_eq_testBit]; exact hmi
          · have hcrowv : (crow n S bitn g k).testBit j = true := by
              rw [crow_testBit hn hkn (by omega) hSlt hbitn hrow]
              exact hij
            have hne : (m &&& crow n S bitn g k) ≠ 0 := by
              exact and_ne_zero_iff.mpr ⟨j, hmj, hcrowv⟩
            simpa using hne

theorem hasEdgeC_spec (n S bitn g m : Nat) (hn : n ≤ 14)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n) (hm : m < 2 ^ (n + 1)) :
    hasEdgeC n S bitn g m = true ↔
      ∃ i, i < n + 1 ∧ m.testBit i = true ∧
        ∃ j, j < n + 1 ∧ m.testBit j = true ∧ cadj n S bitn g i j = true :=
  hasEdgeAux_spec n S bitn g m (n + 1) hn (Nat.le_refl _) hSlt hbitn hrow hm

theorem triFreeAux_spec (n S bitn g m k : Nat) (hn : n ≤ 14) (hk : k ≤ n + 1)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n) (hm : m < 2 ^ (n + 1)) :
    triFreeAux n S bitn g m k = true ↔
      ∀ t, t < k → m.testBit t = true → hasEdgeC n S bitn g (m &&& crow n S bitn g t) = false := by
  induction k with
  | zero => simp [triFreeAux]
  | succ k ih =>
    have hk' : k ≤ n + 1 := by omega
    have ih' := ih hk'
    have hkn : k ≤ n := by omega
    unfold triFreeAux
    by_cases hbit : (((m >>> k) &&& 1) == 1) = true
    · have hmk : m.testBit k = true := by
        rw [← shift_and_one_eq_testBit]; exact hbit
      rw [if_pos hbit]
      by_cases he : hasEdgeC n S bitn g (m &&& crow n S bitn g k) = true
      · rw [if_pos he]
        constructor
        · intro h; simp at h
        · intro h
          have := h k (by omega) hmk
          rw [he] at this
          exact this.symm
      · have hef : hasEdgeC n S bitn g (m &&& crow n S bitn g k) = false :=
          Bool.eq_false_iff.mpr he
        rw [if_neg he]
        rw [ih']
        constructor
        · intro h t htk hmt
          rcases Nat.lt_succ_iff_lt_or_eq.mp htk with hlt | heq
          · exact h t hlt hmt
          · subst t; exact hef
        · intro h t htk hmt
          exact h t (by omega) hmt
    · have hmk : m.testBit k = false := by
        rw [← shift_and_one_eq_testBit]
        exact Bool.eq_false_iff.mpr hbit
      rw [if_neg hbit]
      rw [ih']
      constructor
      · intro h t htk hmt
        rcases Nat.lt_succ_iff_lt_or_eq.mp htk with hlt | heq
        · exact h t hlt hmt
        · subst t; exfalso; rw [hmk] at hmt; exact Bool.false_ne_true hmt
      · intro h t htk hmt
        exact h t (by omega) hmt

theorem triFreeC_spec (n S bitn g m : Nat) (hn : n ≤ 14)
    (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n) (hm : m < 2 ^ (n + 1)) :
    triFreeC n S bitn g m = true ↔
      ∀ t, t < n + 1 → m.testBit t = true →
        hasEdgeC n S bitn g (m &&& crow n S bitn g t) = false :=
  triFreeAux_spec n S bitn g m (n + 1) hn (Nat.le_refl _) hSlt hbitn hrow hm

theorem cadj_symm (n S bitn g i j : Nat) (hi : i ≤ n) (hj : j ≤ n)
    (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i) :
    cadj n S bitn g i j = cadj n S bitn g j i := by
  unfold cadj
  by_cases hin : i = n <;> by_cases hjn : j = n <;> simp [hin, hjn]
  exact hsymm i j (by omega) (by omega)

theorem triFreeC_noTri {n S bitn g m t u v : Nat}
    (hn : n ≤ 14) (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i)
    (hm : m < 2 ^ (n + 1))
    (htf : triFreeC n S bitn g m = true)
    (ht : t < n + 1) (hu : u < n + 1) (hv : v < n + 1)
    (hmt : m.testBit t = true) (hmu : m.testBit u = true) (hmv : m.testBit v = true)
    (htu : cadj n S bitn g t u = true) (huv : cadj n S bitn g u v = true)
    (hvt : cadj n S bitn g v t = true) : False := by
  have hspec := (triFreeC_spec n S bitn g m hn hSlt hbitn hrow hm).mp htf
  have hfalse := hspec t ht hmt
  have htv : cadj n S bitn g t v = true := by
    rw [cadj_symm n S bitn g t v (by omega) (by omega) hsymm]
    exact hvt
  have hcrow_t_u : (crow n S bitn g t).testBit u = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact htu
  have hcrow_t_v : (crow n S bitn g t).testBit v = true := by
    rw [crow_testBit hn (by omega) (by omega) hSlt hbitn hrow]; exact htv
  have hmask_lt : (m &&& crow n S bitn g t) < 2 ^ (n + 1) :=
    Nat.lt_of_le_of_lt Nat.and_le_left hm
  have hmu_mask : (m &&& crow n S bitn g t).testBit u = true := by
    rw [Nat.testBit_and]; simp [hmu, hcrow_t_u]
  have hmv_mask : (m &&& crow n S bitn g t).testBit v = true := by
    rw [Nat.testBit_and]; simp [hmv, hcrow_t_v]
  have htrue : hasEdgeC n S bitn g (m &&& crow n S bitn g t) = true := by
    apply (hasEdgeC_spec n S bitn g _ hn hSlt hbitn hrow hmask_lt).mpr
    exact ⟨u, hu, hmu_mask, v, hv, hmv_mask, huv⟩
  rw [htrue] at hfalse
  exact Bool.false_ne_true hfalse.symm

end Erdos151.Order67.Master.Region14
