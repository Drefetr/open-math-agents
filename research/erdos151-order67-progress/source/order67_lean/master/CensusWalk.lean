import order67_lean.master.CensusLeaf

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem keepHas_test (k u w : Nat) : keepHas k u w = k.testBit (16 * u + w) := by
  unfold keepHas
  rw [and_one_eq, Nat.testBit_shiftRight]
  simp

theorem keepHas_zero (u w : Nat) : keepHas 0 u w = false := by
  rw [keepHas_test]
  simp [Nat.zero_testBit]

theorem ad_delEdge {g a b i j : Nat} (ha : a < 16) (hb : b < 16)
    (hi : i < 16) (hj : j < 16) (hab : a ≠ b) :
    ad (delEdge g a b) i j =
      if ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) then !(ad g i j) else ad g i j := by
  unfold delEdge
  rw [ad_test, ad_test, Nat.testBit_xor, Nat.testBit_or]
  simp only [Nat.testBit_two_pow]
  by_cases h1 : i = a ∧ j = b
  · have hq1 : 16 * a + b = 16 * i + j := by omega
    have hq2 : 16 * b + a ≠ 16 * i + j := by omega
    have hcond : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := Or.inl h1
    rw [if_pos hcond]
    simp [hq1, hq2]
  · by_cases h2 : i = b ∧ j = a
    · have hq1 : 16 * a + b ≠ 16 * i + j := by omega
      have hq2 : 16 * b + a = 16 * i + j := by omega
      have hcond : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := Or.inr h2
      rw [if_pos hcond]
      simp [hq1, hq2]
    · have hq1 : 16 * a + b ≠ 16 * i + j := by omega
      have hq2 : 16 * b + a ≠ 16 * i + j := by omega
      have hcond : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
        intro hh
        rcases hh with e | e
        · exact h1 e
        · exact h2 e
      rw [if_neg hcond]
      simp [hq1, hq2]

theorem ad_delEdge_of_not_pair {g a b i j : Nat} (ha : a < 16) (hb : b < 16)
    (hi : i < 16) (hj : j < 16) (hab : a ≠ b)
    (h : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) :
    ad (delEdge g a b) i j = ad g i j := by
  rw [ad_delEdge ha hb hi hj hab, if_neg h]

theorem ad_delEdge_pair {g a b : Nat} (ha : a < 16) (hb : b < 16) (hab : a ≠ b) :
    ad (delEdge g a b) a b = !(ad g a b) := by
  rw [ad_delEdge ha hb ha hb hab, if_pos (Or.inl ⟨rfl,rfl⟩)]

theorem row_delEdge_lt {n g a b i : Nat} (hn : n ≤ 13) (hi : i < n)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (hrow : rw g i < 2 ^ n) :
    rw (delEdge g a b) i < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj16 : j < 16
  · have hi16 : i < 16 := by omega
    rw [← ad_rw (delEdge g a b) i j hj16]
    have hnot : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      intro hh
      rcases hh with ⟨_,e⟩ | ⟨_,e⟩
      · omega
      · omega
    rw [ad_delEdge_of_not_pair (by omega) (by omega) hi16 hj16 hab hnot]
    rw [ad_rw g i j hj16]
    have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow hpow)
  · have hj16le : 16 ≤ j := by omega
    have hrow16 : rw (delEdge g a b) i < 2 ^ 16 := by
      unfold rw
      have h := Nat.and_le_right (n := delEdge g a b >>> (16 * i)) (m := 65535)
      have h65535 : (65535 : Nat) < 2 ^ 16 := by decide
      omega
    have hpow : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj16le
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow16 hpow)

theorem symm_delEdge {n g a b : Nat} (hn : n ≤ 13) (ha : a < n) (hb : b < n)
    (hab : a ≠ b)
    (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    ad (delEdge g a b) i j = ad (delEdge g a b) j i := by
  rw [ad_delEdge (by omega) (by omega) (by omega) (by omega) hab,
    ad_delEdge (by omega) (by omega) (by omega) (by omega) hab,
    hsymm i j hi hj]
  have hswap : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔
      ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by
    constructor <;> rintro (h | h)
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  by_cases h : ((i = a ∧ j = b) ∨ (i = b ∧ j = a))
  · rw [if_pos h, if_pos (hswap.mp h)]
  · have h' : ¬ ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := fun hh => h (hswap.mpr hh)
    rw [if_neg h, if_neg h']

theorem keepHas_addKeep {k x y i j : Nat} (hx : x < 16) (hy : y < 16)
    (hi : i < 16) (hj : j < 16) (hxy : x ≠ y) :
    keepHas (addKeep k x y) i j =
      if ((i = x ∧ j = y) ∨ (i = y ∧ j = x)) then true else keepHas k i j := by
  unfold addKeep
  rw [keepHas_test, Nat.testBit_or, Nat.testBit_or, keepHas_test]
  simp only [Nat.testBit_two_pow]
  by_cases h1 : i = x ∧ j = y
  · have hq1 : 16 * x + y = 16 * i + j := by omega
    have hq2 : 16 * y + x ≠ 16 * i + j := by omega
    rw [if_pos (Or.inl h1)]
    simp [hq1, hq2]
  · by_cases h2 : i = y ∧ j = x
    · have hq1 : 16 * x + y ≠ 16 * i + j := by omega
      have hq2 : 16 * y + x = 16 * i + j := by omega
      rw [if_pos (Or.inr h2)]
      simp [hq1, hq2]
    · have hq1 : 16 * x + y ≠ 16 * i + j := by omega
      have hq2 : 16 * y + x ≠ 16 * i + j := by omega
      have hcond : ¬ ((i = x ∧ j = y) ∨ (i = y ∧ j = x)) := by
        intro hh; rcases hh with e | e; exact h1 e; exact h2 e
      rw [if_neg hcond]
      simp [hq1, hq2]

theorem degree_le_pop_add {n S bitn g : Nat} (Z : Graph (Fin (n + 1)))
    (hn : n ≤ 13) (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    (hSneigh : ∀ u : Fin (n + 1), u.val < n →
      (S.testBit u.val = true ↔ Z.adj u ⟨n, Nat.lt_succ_self n⟩))
    (u : Fin (n + 1)) (hun : u.val < n) :
    count (Z.adj u) ≤ popOf (rw g u.val) +
      (if S.testBit u.val then 1 else 0) := by
  let Old : Fin (n + 1) → Prop := fun v => (rw g u.val).testBit v.val = true
  let New : Fin (n + 1) → Prop := fun v => v.val = n
  have hOldCount : count Old = popOf (rw g u.val) := by
    have hr := hrow u.val hun
    have hp : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hN : n + 1 ≤ 14 := by omega
    have hbound : rw g u.val < 2 ^ (n + 1) := Nat.lt_trans hr hp
    exact count_maskSet_eq_popOf hN hbound
  have hedgeOld : ∀ v : Fin (n + 1), v.val < n → Z.adj u v → Old v := by
    intro v hvlt hv
    have hc := hsub u v hv
    have hneqU : u.val ≠ n := by omega
    have hneqV : v.val ≠ n := by omega
    have hcad : ad g u.val v.val = true := by
      simpa [cadj, hneqU, hneqV] using hc
    rw [ad_rw g u.val v.val (by omega)] at hcad
    exact hcad
  by_cases hs : S.testBit u.val = true
  · have hif : (if S.testBit u.val then (1 : Nat) else 0) = 1 := by simp [hs]
    rw [hif]
    have hcover : count (Z.adj u) ≤ count Old + count New := by
      apply count_cover_le
      intro v hv
      by_cases hvn : v.val = n
      · exact Or.inr hvn
      · left
        have hvlt : v.val < n := by have := v.isLt; omega
        exact hedgeOld v hvlt hv
    have hNewLe : count New ≤ 1 := by
      have hsubN : count New ≤ count (fun v : Fin (n + 1) => v = Fin.last n) := by
        apply count_mono
        intro v hv
        exact Fin.ext hv
      have hsingle : count (fun v : Fin (n + 1) => v = Fin.last n) = 1 :=
        count_singleton (n := n + 1) (v := Fin.last n)
      omega
    rw [hOldCount] at hcover
    omega
  · have hsfalse : S.testBit u.val = false := Bool.eq_false_iff.mpr hs
    have hif : (if S.testBit u.val then (1 : Nat) else 0) = 0 := by simp [hsfalse]
    rw [hif]
    have hcover : count (Z.adj u) ≤ count Old := by
      apply count_mono
      intro v hv
      by_cases hvn : v.val = n
      · exfalso
        have hvlast : v = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := Fin.ext hvn
        rw [hvlast] at hv
        have hbit : S.testBit u.val = true := (hSneigh u hun).mpr hv
        rw [hsfalse] at hbit
        exact Bool.false_ne_true hbit
      · have hvlt : v.val < n := by have := v.isLt; omega
        exact hedgeOld v hvlt hv
    rw [hOldCount] at hcover
    exact hcover

theorem skipOK_false {n S bitn d g keep : Nat} (Z : Graph (Fin (n + 1)))
    (hn : n ≤ 13) (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    (hSneigh : ∀ u : Fin (n + 1), u.val < n →
      (S.testBit u.val = true ↔ Z.adj u ⟨n, Nat.lt_succ_self n⟩))
    (hmin : ∀ i (hi : i < n), d ≤ count (Z.adj ⟨i, by omega⟩))
    (hkeep : ∀ i j (hi : i < n) (hj : j < n),
      keepHas keep i j = true → Z.adj ⟨i, by omega⟩ ⟨j, by omega⟩)
    {u w : Nat} (hu : u < n) (hw : w < n) (hadfalse : ad g u w = false) :
    skipOK n d g keep u w = false := by
  unfold skipOK
  have hkf : keepHas keep u w = false := by
    apply Bool.eq_false_iff.mpr
    intro hk
    have hadj := hkeep u w hu hw hk
    have hc := hsub _ _ hadj
    have hneqU : u ≠ n := by omega
    have hneqW : w ≠ n := by omega
    have had : ad g u w = true := by
      simpa [cadj, hneqU, hneqW] using hc
    rw [hadfalse] at had
    exact Bool.false_ne_true had
  have hpopFalse : ∀ v (hv : v < n),
      decide (popOf (rw g v) + 2 ≤ d) = false := by
    intro v hv
    rw [decide_eq_false_iff_not]
    intro hle
    have hdu : count (Z.adj (⟨v, by omega⟩ : Fin (n + 1))) ≤
        popOf (rw g v) + (if S.testBit v then (1 : Nat) else 0) := by
      simpa using degree_le_pop_add Z hn hSlt hbitn hrow hsub hSneigh
        (⟨v, by omega⟩ : Fin (n + 1)) hv
    have hminv := hmin v hv
    by_cases hs : S.testBit v = true
    · have hif : (if S.testBit v then (1 : Nat) else 0) = 1 := by simp [hs]
      rw [hif] at hdu
      omega
    · have hsfalse : S.testBit v = false := Bool.eq_false_iff.mpr hs
      have hif : (if S.testBit v then (1 : Nat) else 0) = 0 := by simp [hsfalse]
      rw [hif] at hdu
      omega
  rw [hkf, hpopFalse u hu, hpopFalse w hw]
  rfl

theorem div16_mul_add (u w : Nat) (hw : w < 16) :
    (u * 16 + w) / 16 = u ∧ (u * 16 + w) % 16 = w := by
  constructor <;> omega

theorem hkeep_add {n : Nat} {Z : Graph (Fin (n + 1))} {keep x y : Nat}
    (hn : n ≤ 13) (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (hkeep : ∀ i j (hi : i < n) (hj : j < n),
      keepHas keep i j = true → Z.adj ⟨i, by omega⟩ ⟨j, by omega⟩)
    (hZxy : Z.adj ⟨x, by omega⟩ ⟨y, by omega⟩) :
    ∀ i j (hi : i < n) (hj : j < n),
      keepHas (addKeep keep x y) i j = true →
        Z.adj ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  intro i j hi hj hk
  have hdec := keepHas_addKeep (k := keep) (x := x) (y := y) (i := i) (j := j)
    (by omega) (by omega) (by omega) (by omega) hxy
  rw [hdec] at hk
  by_cases hp : ((i = x ∧ j = y) ∨ (i = y ∧ j = x))
  · rw [if_pos hp] at hk
    rcases hp with ⟨e1,e2⟩ | ⟨e1,e2⟩
    · subst i; subst j; exact hZxy
    · subst i; subst j; exact Z.symm hZxy
  · rw [if_neg hp] at hk
    exact hkeep i j hi hj hk

theorem hsub_delEdge {n S bitn g : Nat} (Z : Graph (Fin (n + 1)))
    (hn : n ≤ 13) (hSlt : S < 2 ^ n) (hbitn : bitn = 2 ^ n)
    (hrow : ∀ i, i < n → rw g i < 2 ^ n)
    (a b : Nat) (hab : a ≠ b) (han : a < n) (hbn : b < n)
    (hsub : ∀ i j : Fin (n + 1), Z.adj i j → cadj n S bitn g i.val j.val = true)
    (hnotab : ¬ Z.adj ⟨a, by omega⟩ ⟨b, by omega⟩) :
    ∀ i j : Fin (n + 1), Z.adj i j →
      cadj n S bitn (delEdge g a b) i.val j.val = true := by
  intro i j hij
  by_cases hin : i.val = n
  · by_cases hjn : j.val = n
    · have hsame : i = j := Fin.ext (hin.trans hjn.symm)
      subst j
      exact (Z.loopless i hij).elim
    · have hc := hsub i j hij
      simp only [cadj, hin, hjn, if_true, if_false] at hc ⊢
      exact hc
  · by_cases hjn : j.val = n
    · have hc := hsub i j hij
      simp only [cadj, hin, hjn, if_true, if_false] at hc ⊢
      exact hc
    · have hi' : i.val < n := by omega
      have hj' : j.val < n := by omega
      have hc : ad g i.val j.val = true := by
        simpa [cadj, hin, hjn] using hsub i j hij
      have hnotpair : ¬ ((i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)) := by
        intro hh
        rcases hh with ⟨e1,e2⟩ | ⟨e1,e2⟩
        · have hiEq : i = (⟨a, by omega⟩ : Fin (n + 1)) := Fin.ext e1
          have hjEq : j = (⟨b, by omega⟩ : Fin (n + 1)) := Fin.ext e2
          rw [hiEq, hjEq] at hij
          exact hnotab hij
        · have hiEq : i = (⟨b, by omega⟩ : Fin (n + 1)) := Fin.ext e1
          have hjEq : j = (⟨a, by omega⟩ : Fin (n + 1)) := Fin.ext e2
          rw [hiEq, hjEq] at hij
          exact hnotab (Z.symm hij)
      have had := ad_delEdge_of_not_pair (g:=g) (a:=a) (b:=b)
        (i:=i.val) (j:=j.val) (by omega) (by omega) (by omega) (by omega) hab hnotpair
      have hc' : ad (delEdge g a b) i.val j.val = true := by
        rw [had]; exact hc
      simpa [cadj, hin, hjn] using hc'

theorem row_delEdge_all {n g a b : Nat} (hn : n ≤ 13) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hrow : ∀ i, i < n → rw g i < 2 ^ n) :
    ∀ i, i < n → rw (delEdge g a b) i < 2 ^ n := by
  intro i hi
  exact row_delEdge_lt hn hi ha hb hab (hrow i hi)

theorem symm_delEdge_all {n g a b : Nat} (hn : n ≤ 13) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hsymm : ∀ i j, i < n → j < n → ad g i j = ad g j i) :
    ∀ i j, i < n → j < n → ad (delEdge g a b) i j = ad (delEdge g a b) j i := by
  intro i j hi hj
  exact symm_delEdge hn ha hb hab hsymm hi hj

end Erdos151.Order67.Master.Region14
