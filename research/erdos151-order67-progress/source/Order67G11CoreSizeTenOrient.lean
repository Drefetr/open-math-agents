import Order67G11CoreSizeTenBits

/-! The predecessor function encoded at a leaf meets every triangle
in both colours and satisfies the crossing-edge condition. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph
open scoped Classical

def arrows (w : Nat) := gather fun i => arrow i (src w i)

theorem arrow_lo (a b : V) {q : Nat} (h : q < 3000) :
    (arrow a b).testBit q = (band a b).testBit q := by
  unfold arrow
  split <;> simp [Nat.testBit_or,Nat.testBit_shiftLeft,show ¬ q ≥ 6000 by omega,show ¬ q ≥ 3000 by omega]

theorem arrow_hi (a b : V) {q : Nat} (h : q < 3000) :
    (arrow a b).testBit (3000+q) = (band b a).testBit q := by
  unfold arrow
  split <;> simp [Nat.testBit_or,Nat.testBit_shiftLeft,show ¬ 3000+q ≥ 6000 by omega,
    band_bound a b (by omega : 3000 ≤ 3000+q)]

theorem arrow_free (a b i j : V) :
    (arrow a b).testBit (6000+(10*i.val+j.val)) = true → a=b ∧ (a=i ∨ a=j) := by
  unfold arrow
  split
  · rename_i h
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,ones,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,at_row,beq_iff_eq] at *
    rintro ((x|⟨_,x⟩)|⟨_,(⟨_,_⟩|⟨_,k,e⟩)⟩)
    · rw [band_bound _ _ (by omega)] at x; contradiction
    · rw [band_bound _ _ (by omega)] at x; contradiction
    · exact ⟨h,Or.inl (Fin.ext (by omega))⟩
    · have : k = i := Fin.ext (by omega)
      exact ⟨h,Or.inr (Fin.ext (by omega))⟩
  · simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      Nat.zero_testBit,Bool.false_eq_true,or_false]
    rintro (x|⟨_,x⟩) <;> rw [band_bound _ _ (by omega)] at x <;> contradiction

def tones (w : Nat) := arrows w ||| (arrows w >>> 3000)

theorem tone_xy (w : Nat) (i j k : V) :
    (tones w).testBit (pos i j k) = red w i j := by
  have h : pos i j k < 3000 := by have := pos_lt i j k; omega
  apply Bool.eq_iff_iff.mpr
  simp only [tones,arrows,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,at_gather,
    arrow_lo _ _ h,arrow_hi _ _ h,band_xy,red,beq_iff_eq]
  grind

theorem tone_xz (w : Nat) (i j k : V) :
    (tones w).testBit (1000+pos i j k) = red w i k := by
  have h : 1000+pos i j k < 3000 := by have := pos_lt i j k; omega
  apply Bool.eq_iff_iff.mpr
  simp only [tones,arrows,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,at_gather,
    arrow_lo _ _ h,arrow_hi _ _ h,band_xz,red,beq_iff_eq]
  grind

theorem tone_yz (w : Nat) (i j k : V) :
    (tones w).testBit (2000+pos i j k) = red w j k := by
  have h : 2000+pos i j k < 3000 := by have := pos_lt i j k; omega
  apply Bool.eq_iff_iff.mpr
  simp only [tones,arrows,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,at_gather,
    arrow_lo _ _ h,arrow_hi _ _ h,band_yz,red,beq_iff_eq]
  grind

structure Valid (A : SimpleGraph V) (w : Nat) : Prop where
  triangle : ∀ i j k, A.Adj i j → A.Adj j k → A.Adj k i →
    ¬ (red w i j = red w j k ∧ red w j k = red w k i)
  heads : ∀ i j, A.Adj i j → src w i ≠ i → src w j ≠ j → red w i j = false →
    src w i = src w j ∨ A.Adj i (src w j) ∨ A.Adj j (src w i)

theorem red_comm (w : Nat) (i j : V) : red w i j = red w j i := Bool.or_comm _ _

set_option exponentiation.threshold 3100 in
theorem orient_sound {A : SimpleGraph V} {w yes no : Nat} (posY : Records yes A.Adj)
    (neg : Records no (fun i j => ¬ A.Adj i j)) (ok : orient yes no w = true) : Valid A w := by
  obtain ⟨heads,tri⟩ := Bool.and_eq_true_iff.mp ok
  change fill 1000 (no ||| (no >>> 1000) ||| (no >>> 2000) |||
    (tones w ^^^ (tones w >>> 1000)) ||| (tones w ^^^ (tones w >>> 2000))) = true at tri
  constructor
  · intro i j k ij jk ki bad
    have h := at_fill tri (pos_lt i j k)
    have e := (bad.1.trans bad.2).trans (red_comm w k i)
    simp only [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,tone_xy,tone_xz,tone_yz,
      ← bad.1,← e,Bool.xor_self,Bool.or_false,Bool.or_eq_true] at h
    rcases neg i j k with ⟨a,b,c⟩
    exact h.elim (fun h => h.elim (fun z => a z ij) (fun z => b z ki.symm)) (fun z => c z jk)
  · intro i j ij hi hj blue
    have h := at_fill heads (show 10*i.val+j.val < 100 by omega)
    let t := ((arrows w >>> 1000) &&& (arrows w >>> 2000)) |||
      ((arrows w >>> 1000) &&& (yes >>> 2000)) ||| ((arrows w >>> 2000) &&& (yes >>> 1000))
    change (no ||| tones w ||| (arrows w >>> 6000) ||| gather (fun k => t >>> (100*k.val))).testBit
      (10*i.val+j.val) = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,at_gather] at h
    rcases h with ((a|b)|c)|⟨k,d⟩
    · exact (neg.pair_at a ij).elim
    · have e := tone_xy w i j 0
      have bit : (tones w).testBit (10*i.val+j.val) = false := by simpa [pos] using e.trans blue
      rw [bit] at b; contradiction
    · obtain ⟨a,ha⟩ := (at_gather _ _).mp c
      obtain ⟨eq,rfl|rfl⟩ := arrow_free a (src w a) i j ha
      · exact (hi eq.symm).elim
      · exact (hj eq.symm).elim
    · rw [show 100*k.val+(10*i.val+j.val) = pos i j k by unfold pos; omega] at d
      have hx : 1000+pos i j k < 3000 := by have := pos_lt i j k; omega
      have hy : 2000+pos i j k < 3000 := by have := pos_lt i j k; omega
      simp only [t,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Bool.or_eq_true,
        Bool.and_eq_true,arrows,at_gather,arrow_lo _ _ hx,arrow_lo _ _ hy,band_xz,band_yz] at d
      have q := posY i j k
      grind

#print axioms orient_sound
end Erdos151.Order67.G11Core.Ten
