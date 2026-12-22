import order67_lean.master.CensusPacked
import order67_lean.master.CensusBitSetSpec
import order67_lean.master.CensusCandSpec
import order67_lean.master.CensusPopSpec

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem shift_and_one_eq_testBit (S k : Nat) :
    (((S >>> k) &&& 1) == 1) = S.testBit k := by
  rw [and_one_eq, Nat.testBit_shiftRight]
  simp

theorem bitSet_testBit {k m : Nat} (hk : k < 14) (hm : m < 16384) :
    (bitSet k).testBit m = m.testBit k := by
  rw [bitSet_spec hk hm, shift_and_one_eq_testBit]

theorem fullMask_testBit {S : Nat} (hS : S < 16384) : fullMask.testBit S = true := by
  rw [fullMask, Nat.testBit_two_pow_sub_one]
  simp [hS]

/-- `u` sees an edge of `P[S]` inside its neighbourhood, with endpoints below `n`. -/
def Sees (n P u S : Nat) : Prop :=
  ∃ a, a < n ∧ ∃ b, b < n ∧ seeStep P u a b = true ∧
    S.testBit a = true ∧ S.testBit b = true

theorem seeAux_testBit (P u a b S : Nat) (ha : a < 14) (hb : b ≤ 14)
    (hS : S < 16384) :
    ((seeAux P u a b).testBit S = true) ↔
      ∃ q, q < b ∧ seeStep P u a q = true ∧
        S.testBit a = true ∧ S.testBit q = true := by
  induction b with
  | zero => simp [seeAux]
  | succ b ih =>
    have hb14 : b < 14 := by omega
    have ih' := ih (by omega)
    unfold seeAux
    by_cases hs : seeStep P u a b = true
    · rw [if_pos hs]
      simp only [Nat.testBit_or, Nat.testBit_and,
        bitSet_testBit ha hS, bitSet_testBit hb14 hS, Bool.and_eq_true, Bool.or_eq_true]
      rw [ih']
      constructor
      · rintro (h | h)
        · exact ⟨b, by omega, hs, h.1, h.2⟩
        · rcases h with ⟨q,hq,hsq,hat,hqt⟩
          exact ⟨q, by omega, hsq, hat, hqt⟩
      · rintro ⟨q,hq,hsq,hat,hqt⟩
        by_cases hqb : q = b
        · subst q; exact Or.inl ⟨hat,hqt⟩
        · exact Or.inr ⟨q, by omega, hsq, hat, hqt⟩
    · rw [if_neg hs]
      rw [ih']
      constructor
      · rintro ⟨q,hq,hsq,hat,hqt⟩
        exact ⟨q, by omega, hsq, hat, hqt⟩
      · rintro ⟨q,hq,hsq,hat,hqt⟩
        have hne : q ≠ b := by
          intro e; subst q; exact hs hsq
        exact ⟨q, by omega, hsq, hat, hqt⟩

theorem seeAux2_testBit (P u n a S : Nat) (ha : a ≤ n) (hn : n ≤ 14)
    (hS : S < 16384) :
    ((seeAux2 P u n a).testBit S = true) ↔
      ∃ x, x < a ∧ ∃ b, b < n ∧ seeStep P u x b = true ∧
        S.testBit x = true ∧ S.testBit b = true := by
  induction a with
  | zero => simp [seeAux2]
  | succ a ih =>
    have han : a < n := by omega
    have ha14 : a < 14 := by omega
    have ih' := ih (by omega)
    unfold seeAux2
    rw [Nat.testBit_or, Bool.or_eq_true, seeAux_testBit P u a n S ha14 hn hS, ih']
    constructor
    · rintro (⟨b,hb,hs,hat,hbt⟩ | ⟨x,hx,b,hb,hs,hxt,hbt⟩)
      · exact ⟨a, by omega, b, hb, hs, hat, hbt⟩
      · exact ⟨x, by omega, b, hb, hs, hxt, hbt⟩
    · rintro ⟨x,hx,b,hb,hs,hxt,hbt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact .inr ⟨x,hlt,b,hb,hs,hxt,hbt⟩
      · exact .inl ⟨b,hb,hs,hxt,hbt⟩

def FiltOK (n P S : Nat) : Prop :=
  ∀ u, u < n → S.testBit u = true ∨ Sees n P u S

theorem filtAux_testBit (n P u S : Nat) (hu : u ≤ n) (hn : n ≤ 14)
    (hS : S < 16384) :
    ((filtAux n P u).testBit S = true) ↔
      ∀ v, v < u → S.testBit v = true ∨ Sees n P v S := by
  induction u with
  | zero =>
    simp only [filtAux]
    constructor
    · intro _ v hv; omega
    · intro _; exact fullMask_testBit hS
  | succ u ih =>
    have hun : u < n := by omega
    have hu14 : u < 14 := by omega
    have ih' := ih (by omega)
    unfold filtAux
    rw [Nat.testBit_and, Bool.and_eq_true, ih', Nat.testBit_or,
      Bool.or_eq_true, bitSet_testBit hu14 hS,
      seeAux2_testBit P u n n S (by omega) hn hS]
    constructor
    · intro h v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
      · exact h.1 v hvlt
      · subst v; exact h.2
    · intro h
      constructor
      · intro v hv
        exact h v (by omega)
      · exact h u (by omega)

theorem filtBits_testBit (n P S : Nat) (hn : n ≤ 14) (hS : S < 16384) :
    (filtBits n P).testBit S = true ↔ FiltOK n P S :=
  filtAux_testBit n P n S (Nat.le_refl n) hn hS

def Filt3OK (n P S : Nat) : Prop :=
  ∀ u, u < n → 7 ≤ popOf (rw P u) → (S.testBit u = false ∨ Sees n P u S)

theorem filt3Aux_testBit (n P u S : Nat) (hu : u ≤ n) (hn : n ≤ 14)
    (hS : S < 16384) :
    ((filt3Aux n P u).testBit S = true) ↔
      ∀ v, v < u → 7 ≤ popOf (rw P v) → (S.testBit v = false ∨ Sees n P v S) := by
  induction u with
  | zero =>
    simp only [filt3Aux]
    constructor
    · intro _ v hv; omega
    · intro _; exact fullMask_testBit hS
  | succ u ih =>
    have hun : u < n := by omega
    have hu14 : u < 14 := by omega
    have ih' := ih (by omega)
    unfold filt3Aux
    by_cases hd : 7 ≤ popOf (rw P u)
    · rw [if_pos hd]
      rw [Nat.testBit_and, Bool.and_eq_true, ih', Nat.testBit_or,
        Bool.or_eq_true, Nat.testBit_xor, fullMask_testBit hS, Bool.true_xor,
        bitSet_testBit hu14 hS, seeAux2_testBit P u n n S (by omega) hn hS]
      constructor
      · intro h v hv hdv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
        · exact h.1 v hvlt hdv
        · subst v
          rcases h.2 with hnot | hs
          · left
            cases hc : S.testBit u <;> simp_all
          · right; exact hs
      · intro h
        constructor
        · intro v hv hdv; exact h v (by omega) hdv
        · rcases h u (by omega) hd with hnot | hs
          · left
            cases hc : S.testBit u <;> simp_all
          · right; exact hs
    · rw [if_neg hd]
      rw [ih']
      constructor
      · intro h v hv hdv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
        · exact h v hvlt hdv
        · subst v; omega
      · intro h v hv hdv
        exact h v (by omega) hdv

theorem filt3Bits_testBit (n P S : Nat) (hn : n ≤ 14) (hS : S < 16384) :
    (filt3Bits n P).testBit S = true ↔ Filt3OK n P S :=
  filt3Aux_testBit n P n S (Nat.le_refl n) hn hS

theorem bottomAux_testBit (n P delta u S : Nat) (hu : u ≤ n) (hn : n ≤ 14)
    (hS : S < 16384) :
    ((bottomAux n P delta u).testBit S = true) ↔
      ∀ v, v < u → popOf (rw P v) = delta → S.testBit v = true := by
  induction u with
  | zero =>
    simp only [bottomAux]
    constructor
    · intro _ v hv; omega
    · intro _; exact fullMask_testBit hS
  | succ u ih =>
    have hun : u < n := by omega
    have hu14 : u < 14 := by omega
    have ih' := ih (by omega)
    unfold bottomAux
    by_cases hd : popOf (rw P u) = delta
    · rw [if_pos hd]
      rw [Nat.testBit_and, Bool.and_eq_true, ih', bitSet_testBit hu14 hS]
      constructor
      · intro h v hv hdv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
        · exact h.1 v hvlt hdv
        · subst v; exact h.2
      · intro h
        constructor
        · intro v hv; exact h v (by omega)
        · exact h u (by omega) hd
    · rw [if_neg hd]
      rw [ih']
      constructor
      · intro h v hv hdv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
        · exact h v hvlt hdv
        · subst v; exact (hd hdv).elim
      · intro h v hv hdv
        exact h v (by omega) hdv

theorem deltaAux_spec (n P k acc : Nat) :
    let r := deltaAux n P k acc
    r ≤ acc ∧ (∀ v, v < k → r ≤ popOf (rw P v)) ∧
      (r = acc ∨ ∃ v, v < k ∧ r = popOf (rw P v)) := by
  induction k generalizing acc with
  | zero =>
    refine ⟨Nat.le_refl acc, ?_, Or.inl rfl⟩
    intro v hv
    omega
  | succ k ih =>
    simp only [deltaAux]
    let acc' := if popOf (rw P k) < acc then popOf (rw P k) else acc
    have hacc' : acc' ≤ acc ∧ acc' ≤ popOf (rw P k) ∧ (acc' = acc ∨ acc' = popOf (rw P k)) := by
      unfold acc'
      split <;> omega
    have hih := ih acc'
    refine ⟨Nat.le_trans hih.1 hacc'.1, ?_, ?_⟩
    · intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
      · exact hih.2.1 v hvlt
      · subst v; exact Nat.le_trans hih.1 hacc'.2.1
    · rcases hih.2.2 with heq | ⟨v,hv,heq⟩
      · rcases hacc'.2.2 with he | he
        · exact Or.inl (heq.trans he)
        · exact Or.inr ⟨k, by omega, heq.trans he⟩
      · exact Or.inr ⟨v, by omega, heq⟩

theorem popOf_le_14 (m : Nat) : popOf m ≤ 14 := by
  have h : ∀ k, ((m >>> k) &&& 1) ≤ 1 := fun k => Nat.and_le_right
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  unfold popOf
  omega

theorem deltaOf_spec (n P : Nat) (hn : 0 < n) :
    (∀ v, v < n → deltaOf n P ≤ popOf (rw P v)) ∧
      ∃ v, v < n ∧ deltaOf n P = popOf (rw P v) := by
  have h := deltaAux_spec n P n 99
  have hle := h.2.1 0 hn
  have hne : deltaOf n P ≠ 99 := by
    intro e
    have hd99 : deltaAux n P n 99 = 99 := by simpa [deltaOf] using e
    rw [hd99] at hle
    have hdeg := popOf_le_14 (rw P 0)
    omega
  refine ⟨h.2.1, ?_⟩
  rcases h.2.2 with heq | hex
  · exact (hne heq).elim
  · exact hex

def NeedReady (n P delta S : Nat) : Prop :=
  let d := popOf S
  d < 9 ∧ 2 ≤ d ∧ d ≤ 7 ∧ d ≤ delta + 1 ∧ 2 * (n - d) ≤ 5 * d ∧
    (d = delta + 1 → ∀ u, u < n → popOf (rw P u) = delta → S.testBit u = true)

theorem needTerm_testBit {n P delta q S : Nat} (hq9 : q < 9) (hq2 : 2 ≤ q)
    (hq7 : q ≤ 7) (hdq : q ≤ delta + 1) (hbound : 2 * (n - q) ≤ 5 * q)
    (hn : n ≤ 14) (hSlt : S < 16384) (hpop : popOf S = q)
    (hf : (filtBits n P).testBit S = true)
    (hf3 : (filt3Bits n P).testBit S = true)
    (hboundS : S < 2 ^ n)
    (hbot : q = delta + 1 → ∀ u, u < n → popOf (rw P u) = delta → S.testBit u = true) :
    ((candSet q &&& filtBits n P &&& filt3Bits n P &&& (2 ^ (2 ^ n) - 1) &&&
      (if q = delta + 1 then bottomAux n P delta n else fullMask)).testBit S) = true := by
  have hcand : (candSet q).testBit S = true := by
    rw [candSet_spec hq9 hSlt]
    simp [hpop]
  have hboundbit : (2 ^ (2 ^ n) - 1).testBit S = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp [hboundS]
  have hlast : ((if q = delta + 1 then bottomAux n P delta n else fullMask).testBit S) = true := by
    by_cases heq : q = delta + 1
    · rw [if_pos heq]
      have hbt := (bottomAux_testBit n P delta n S (Nat.le_refl n) hn hSlt).mpr
        (hbot heq)
      exact hbt
    · rw [if_neg heq]
      exact fullMask_testBit hSlt
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
    hcand, Bool.true_and, hf, Bool.true_and, hf3, Bool.true_and, hboundbit,
    Bool.true_and, hlast]

theorem needAux_covers (n P delta q k S : Nat) (hqk : q ≤ k) (hqpos : 1 ≤ q)
    (hq9 : q < 9) (hq2 : 2 ≤ q) (hq7 : q ≤ 7) (hdq : q ≤ delta + 1)
    (hbound : 2 * (n - q) ≤ 5 * q) (hn : n ≤ 14) (hSlt : S < 16384)
    (hpop : popOf S = q) (hf : (filtBits n P).testBit S = true)
    (hf3 : (filt3Bits n P).testBit S = true) (hboundS : S < 2 ^ n)
    (hbot : q = delta + 1 → ∀ u, u < n → popOf (rw P u) = delta → S.testBit u = true) :
    (needAux n P delta k).testBit S = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold needAux
    by_cases hqeq : q = k + 1
    · have hcond : (decide (2 ≤ k + 1) && decide (k + 1 ≤ 7) &&
          decide (k + 1 ≤ delta + 1) && decide (2 * (n - (k + 1)) ≤ 5 * (k + 1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [if_pos hcond]
      rw [Nat.testBit_or, Bool.or_eq_true]
      right
      have hterm := needTerm_testBit (q := q) (delta := delta) (P := P) (n := n) (S := S)
        hq9 hq2 hq7 hdq hbound hn hSlt hpop hf hf3 hboundS hbot
      simpa [hqeq] using hterm
    · have hqle : q ≤ k := by omega
      have hih := ih hqle
      by_cases hcond : (decide (2 ≤ k + 1) && decide (k + 1 ≤ 7) &&
          decide (k + 1 ≤ delta + 1) && decide (2 * (n - (k + 1)) ≤ 5 * (k + 1))) = true
      · rw [if_pos hcond]
        rw [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl hih
      · rw [if_neg hcond]
        exact hih

theorem needBits_covers {n P S : Nat} (hn : n ≤ 14) (hSlt : S < 16384)
    (hpops : popOf S < 9 ∧ 2 ≤ popOf S ∧ popOf S ≤ 7 ∧
      popOf S ≤ deltaOf n P + 1 ∧ 2 * (n - popOf S) ≤ 5 * popOf S)
    (hf : (filtBits n P).testBit S = true)
    (hf3 : (filt3Bits n P).testBit S = true) (hboundS : S < 2 ^ n)
    (hbot : popOf S = deltaOf n P + 1 →
      ∀ u, u < n → popOf (rw P u) = deltaOf n P → S.testBit u = true) :
    (needBits n P).testBit S = true := by
  unfold needBits
  exact needAux_covers n P (deltaOf n P) (popOf S) 8 S
    (by omega) (by omega) hpops.1 hpops.2.1 hpops.2.2.1 hpops.2.2.2.1
    hpops.2.2.2.2 hn hSlt rfl hf hf3 hboundS hbot

end Erdos151.Order67.Master.Region14
