import Order67G11CoreSizeTenCheck
import Order67G11CoreSizeTenSurface

/-! Coordinates and shift identities for the three adjacency arrays. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph
open scoped Classical

theorem at_gather (f : V → Nat) (q : Nat) :
    (gather f).testBit q = true ↔ ∃ i, (f i).testBit q = true := by
  simp only [gather,Nat.testBit_or,Bool.or_eq_true,V,Fin.exists_fin_succ,Fin.exists_fin_zero]
  simp only [or_assoc,or_false]
  rfl

theorem at_fill {m x : Nat} (h : fill m x = true) {q : Nat} (hq : q < m) :
    x.testBit q = true := by
  have t := congrArg (fun y : Nat => y.testBit q) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hq] using t

theorem at_row (q : Nat) : row.testBit q = true ↔ ∃ i : V, 10*i.val = q := by
  simp only [row,at_gather,Nat.testBit_two_pow,decide_eq_true_eq]

theorem at_plane (q : Nat) : plane.testBit q = true ↔ ∃ i : V, 100*i.val = q := by
  simp only [plane,at_gather,Nat.testBit_two_pow,decide_eq_true_eq]

def pos (i j k : V) := 100*k.val + 10*i.val + j.val

theorem at_band (a b : V) (q : Nat) :
    (band a b).testBit q = true ↔
      (∃ k, q = pos a b k) ∨ (∃ j, q = 1000+pos a j b) ∨ (∃ i, q = 2000+pos i a b) := by
  simp only [band,ones,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,at_plane,at_row,pos]
  constructor
  · rintro ((⟨h,k,e⟩|⟨h,e⟩)|⟨h,i,e⟩)
    · exact Or.inl ⟨k,by omega⟩
    · exact Or.inr (Or.inl ⟨⟨q-(1000+100*b.val+10*a.val),e⟩,by simp; omega⟩)
    · exact Or.inr (Or.inr ⟨i,by omega⟩)
  · rintro (⟨k,e⟩|⟨j,e⟩|⟨i,e⟩)
    · exact Or.inl (Or.inl ⟨by omega,k,by omega⟩)
    · exact Or.inl (Or.inr ⟨by omega,by omega⟩)
    · exact Or.inr ⟨by omega,i,by omega⟩

theorem pos_lt (i j k : V) : pos i j k < 1000 := by unfold pos; omega

private theorem same_pos {a b c i j k : V} (e : pos i j k = pos a b c) :
    i = a ∧ j = b ∧ k = c := by
  unfold pos at e
  have h : k = c := Fin.ext (by omega)
  subst k
  have h : i = a := Fin.ext (by omega)
  exact ⟨h, Fin.ext (by omega), rfl⟩

theorem band_xy (a b i j k : V) : (band a b).testBit (pos i j k) = true ↔ i = a ∧ j = b := by
  rw [at_band]
  constructor
  · rintro (⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩)
    · have aux := same_pos h
      exact ⟨aux.1,aux.2.1⟩
    · unfold pos at h; omega
    · unfold pos at h; omega
  · rintro ⟨rfl,rfl⟩; exact Or.inl ⟨k,rfl⟩

theorem band_xz (a b i j k : V) : (band a b).testBit (1000+pos i j k) = true ↔ i = a ∧ k = b := by
  rw [at_band]
  constructor
  · rintro (⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩)
    · unfold pos at h; omega
    · have aux := same_pos (Nat.add_left_cancel h)
      exact ⟨aux.1,aux.2.2⟩
    · unfold pos at h; omega
  · rintro ⟨rfl,rfl⟩; exact Or.inr (Or.inl ⟨j,rfl⟩)

theorem band_yz (a b i j k : V) : (band a b).testBit (2000+pos i j k) = true ↔ j = a ∧ k = b := by
  rw [at_band]
  constructor
  · rintro (⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩)
    · unfold pos at h; omega
    · unfold pos at h; omega
    · exact (same_pos (Nat.add_left_cancel h)).2
  · rintro ⟨rfl,rfl⟩; exact Or.inr (Or.inr ⟨i,rfl⟩)

theorem band_bound (a b : V) {q : Nat} (h : 3000 ≤ q) :
    (band a b).testBit q = false := by
  rw [Bool.eq_false_iff,ne_eq,at_band]
  rintro (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩) <;> unfold pos at h <;> omega

def Records (m : Nat) (P : V → V → Prop) : Prop :=
  ∀ i j k, ((m.testBit (pos i j k) = true → P i j) ∧
    (m.testBit (1000+pos i j k) = true → P i k) ∧ (m.testBit (2000+pos i j k) = true → P j k))

set_option exponentiation.threshold 3100 in
theorem Records.put_pair {m : Nat} {P : V → V → Prop} (old : Records m P) {a b : V}
    (ab : P a b) (ba : P b a) : Records (put m a b) P := by
  intro i j k
  simp only [put,Nat.testBit_or,Bool.or_eq_true,band_xy,band_xz,band_yz]
  have := old i j k
  grind

theorem Records.pair_at {m : Nat} {P : V → V → Prop} (h : Records m P)
    {i j : V} (p : pair m i j = true) : P i j := by
  apply (h i j 0).1
  simpa [pair,pos] using p

theorem initial_records {A : SimpleGraph V} (a : A.Adj 9 8) (b : A.Adj 9 7)
    (c : A.Adj 8 7) : Records initial A.Adj := by
  have empty : Records 0 A.Adj := by simp [Records]
  exact ((empty.put_pair a a.symm).put_pair b b.symm).put_pair c c.symm

theorem loops_records (A : SimpleGraph V) : Records loops (fun i j => ¬ A.Adj i j) := by
  intro i j k
  simp only [loops,at_gather,band_xy,band_xz,band_yz]
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨a,rfl,rfl⟩ <;> exact A.loopless.irrefl _

end Erdos151.Order67.G11Core.Ten
