import order67_lean.master.CensusCheck

/-! Packing bridge between the 224-bit graph representation used by the
certificate checker and ordinary `Graph (Fin n)` objects. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

theorem and_one_eq (x : Nat) : (x &&& 1 == 1) = x.testBit 0 := by
  have h := Nat.testBit_and x 1 0
  have h1 : (1 : Nat).testBit 0 = true := by decide
  rw [h1, Bool.and_true] at h
  have hle : (x &&& 1) ≤ 1 := Nat.and_le_right
  have hv : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by omega
  rcases hv with hv | hv
  · have h0 : x.testBit 0 = false := by rw [← h, hv]; simp
    rw [h0, hv]
    rfl
  · have h0 : x.testBit 0 = true := by rw [← h, hv]; decide
    rw [h0, hv]
    rfl

theorem ad_test (g i j : Nat) : ad g i j = g.testBit (16*i+j) := by
  unfold ad
  rw [and_one_eq, Nat.testBit_shiftRight]
  simp

theorem ad_rw (g i j : Nat) (hj : j < 16) : ad g i j = (rw g i).testBit j := by
  rw [ad_test]
  unfold rw
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hbit : (65535:Nat).testBit j = true := by
    have h : (65535:Nat) = 2^16 - 1 := by decide
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [hj]
  rw [hbit, Bool.and_true]

/-- Convert a packed matrix into the fourteen-row representation. -/
def toRows (g : Nat) : Rows := (List.range 14).map fun i => rw g i

theorem row_toRows (g i : Nat) (hi : i < 14) : row (toRows g) i = rw g i := by
  unfold row toRows
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Row support and symmetry/looplessness. -/
def supportB (m g : Nat) : Bool :=
  decide (g < 2 ^ 224) &&
    (List.range 14).all (fun i =>
      if i < m then decide (rw g i < 2 ^ m) else rw g i == 0)

def symmB (m g : Nat) : Bool :=
  (List.range m).all fun i => (List.range m).all fun j => ad g i j == ad g j i

def loopB (m g : Nat) : Bool :=
  (List.range m).all fun i => !ad g i i

def k4RowB (m g v : Nat) : Bool :=
  let S := rw g v
  (List.range m).all fun a =>
    !S.testBit a || (List.range m).all fun b =>
      !S.testBit b || !ad g a b ||
        (S &&& rw g a &&& rw g b) == 0

def k4B (m g : Nat) : Bool :=
  (List.range m).all fun v => k4RowB m g v

def goodB (m g : Nat) : Bool :=
  decide (m ≤ 14) && decide (g < 2 ^ 224) && supportB m g &&
    symmB m g && loopB m g && k4B m g

/-- Semantic properties of a packed graph of order `m`. -/
def PackedGood (m g : Nat) : Prop :=
  m ≤ 14 ∧
  (∀ i j, i < 14 → j < 14 → ad g i j = true → i < m ∧ j < m) ∧
  (∀ i j, i < m → j < m → ad g i j = ad g j i) ∧
  (∀ i, i < m → ad g i i = false) ∧
  (∀ v a b c, v < m → a < m → b < m → c < m →
    ad g v a = true → ad g v b = true → ad g v c = true →
    ad g a b = true → ad g b c = true → ad g c a = true → False) ∧
  (∀ i, i < m → rw g i < 2 ^ m)

theorem goodB_sound {m g : Nat} (h : goodB m g = true) : PackedGood m g := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm,hg⟩,hs⟩,hy⟩,hl⟩,hk⟩ := h
  simp only [supportB, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [symmB] at hy
  simp only [loopB] at hl
  simp only [k4B] at hk
  have hsymm : ∀ i j, i < m → j < m → ad g i j = ad g j i := by
    intro i j hi hj
    have h1 := List.all_eq_true.mp hy i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    simpa using h2
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj ha
    have hbit : (rw g i).testBit j = true := by
      rw [← ad_rw g i j (by omega)]
      exact ha
    by_cases him : i < m
    · refine ⟨him, ?_⟩
      apply Classical.byContradiction
      intro hjm
      have hrow := List.all_eq_true.mp hs.2 i (List.mem_range.mpr hi)
      simp only [if_pos him, decide_eq_true_eq] at hrow
      have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hjm)
      have hfalse : (rw g i).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow hpow)
      rw [hbit] at hfalse
      exact Bool.false_ne_true hfalse.symm
    · exfalso
      have hrow := List.all_eq_true.mp hs.2 i (List.mem_range.mpr hi)
      simp only [if_neg him] at hrow
      have hrw0 : rw g i = 0 := by simpa using hrow
      rw [hrw0] at hbit
      rw [Nat.zero_testBit] at hbit
      exact Bool.false_ne_true hbit
  · intro i j hi hj
    exact hsymm i j hi hj
  · intro i hi
    have := List.all_eq_true.mp hl i (List.mem_range.mpr hi)
    simpa using this
  · intro v a b c hv ha hb hc hva hvb hvc hab hbc hca
    have hrow := k4RowB m g v
    have hk4 := List.all_eq_true.mp hk v (List.mem_range.mpr hv)
    change k4RowB m g v = true at hk4
    simp only [k4RowB] at hk4
    have ha' : (rw g v).testBit a = true := by
      rw [← ad_rw g v a (by omega)]; exact hva
    have hb' : (rw g v).testBit b = true := by
      rw [← ad_rw g v b (by omega)]; exact hvb
    have hc' : (rw g v).testBit c = true := by
      rw [← ad_rw g v c (by omega)]; exact hvc
    have habrw : ad g a b = true := hab
    have hba : ad g b c ∧ ad g c a := ⟨hbc,hca⟩
    have haRow := List.all_eq_true.mp hk4 a (List.mem_range.mpr ha)
    simp only [ha', Bool.not_true, Bool.false_or] at haRow
    have hbRow := List.all_eq_true.mp haRow b (List.mem_range.mpr hb)
    simp only [hb', habrw, Bool.not_true, Bool.false_or, Bool.and_true] at hbRow
    have hzero : ((rw g v) &&& rw g a &&& rw g b) = 0 := by
      have := hbRow
      -- hbRow is the intersection test after simplifying the earlier guards
      simpa using this
    have hcIn : (((rw g v) &&& rw g a &&& rw g b).testBit c) = true := by
      rw [Nat.testBit_and, Nat.testBit_and, hc']
      have hac : (rw g a).testBit c = true := by
        rw [← ad_rw g a c (by omega)]
        rw [hsymm a c ha hc]
        exact hca
      have hbc' : (rw g b).testBit c = true := by
        rw [← ad_rw g b c (by omega)]
        exact hbc
      simp [hac,hbc']
    rw [hzero] at hcIn
    simp at hcIn
  · intro i hi
    have hrow := List.all_eq_true.mp hs.2 i (List.mem_range.mpr (by omega))
    simp only [if_pos hi, decide_eq_true_eq] at hrow
    exact hrow

/-- The graph on `Fin m` represented by a good packed matrix. -/
def packedGraph (m g : Nat) (h : PackedGood m g) : Graph (Fin m) where
  adj i j := ad g i.val j.val = true
  symm := by
    intro x y e
    have hs := h.2.2.1 x.val y.val x.isLt y.isLt
    rw [hs] at e
    exact e
  loopless := by
    intro x e
    have hl := h.2.2.2.1 x.val x.isLt
    rw [hl] at e
    exact Bool.false_ne_true e

theorem packedGraph_k4free (m g : Nat) (h : PackedGood m g) :
    K4Free (packedGraph m g h) := by
  intro v a b c hva hvb hvc t
  exact h.2.2.2.2.1 v.val a.val b.val c.val v.isLt a.isLt b.isLt c.isLt
    hva hvb hvc t.1 t.2.1 t.2.2

end Erdos151.Order67.Master.Region14
