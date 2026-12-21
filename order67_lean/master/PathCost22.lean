import order67_lean.master.Relaxed28Cost
import order67_lean.master.PathRank22

/-! For a heavy omitted pair the K4 condition on adjacent sixes
saves one degree. For a light pair, cap each induced degree at ten
to obtain a common linear bound on the three prices. -/
namespace Erdos151.Order67.Master.Missed22
open PathRank
open private ends from order67_lean.pathrank.Drop
open private endThreshold midThreshold from order67_lean.master.PathOmit20

private theorem end_line {r : Int} (a : Position 1 r) (lo : 6 ≤ a.K) :
    end20 a.k + 1524*(8-a.K) ≤ 3980 - 842*(min 10 a.K-6) := by
  have := a.minDeg
  have := a.sub
  have := a.cap
  have ks : a.k = 5 ∨ a.k = 6 ∨ a.k = 7 ∨ a.k = 8 ∨ a.k = 9 ∨
      a.k = 10 ∨ a.k = 11 ∨ a.k = 12 := by omega
  rcases ks with h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [end20,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;> omega

private theorem mid_line {r : Int} (b : Position 2 r) (lo : 6 ≤ b.K) :
    mid20 b.k + 1524*(8-b.K) ≤ 3936 - 842*(min 10 b.K-6) := by
  have := b.minDeg
  have := b.sub
  have := b.cap
  have ks : b.k = 4 ∨ b.k = 5 ∨ b.k = 6 ∨ b.k = 7 ∨ b.k = 8 ∨
      b.k = 9 ∨ b.k = 10 ∨ b.k = 11 ∨ b.k = 12 := by omega
  rcases ks with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [mid20,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;> omega

set_option maxHeartbeats 900000 in
theorem cost {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : W+r = 28) (core : 17 ≤ W) (rr : 2 ≤ r)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 22-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 312+760*W-(end20 a.k + mid20 b.k + end20 c.k))
    (pair : r = 2 → h = 0 →
      (a.K = 6 → 8 ≤ b.K ∧ 7 ≤ c.K) ∧
      (c.K = 6 → 8 ≤ b.K ∧ 7 ≤ a.K) ∧
      (b.K = 6 → 8 ≤ a.K ∧ 8 ≤ c.K))
    (triple : r = 3 → b.K = 5 → 6 ≤ a.K ∧ 6 ≤ c.K)
    (edge : r = 2 → b.K = 6 → a.K ≠ 6 ∧ c.K ≠ 6)
    (tips : r = 3 → h = 0 → a.K = 5 → c.K ≠ 5)
    (eight : r = 8 → h = 0 → m ≤ 16)
    (later : 9 ≤ r → 24 ≤ Δ) :
    r = 2 ∧ h = 0 ∧ a.K + b.K + c.K ≤ 22 := by
  by_cases large : 4 ≤ r
  · have ha := ends a
    have hc := ends c
    have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
      (Int.le_trans b.minDeg b.sub)
    have total : 1524 * Δ + 760 * W ≤ 1524 * 22 + a.net + b.net + c.net := by
      unfold Position.net
      omega
    by_cases last : 9 ≤ r
    · have := later last
      omega
    have opts : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases opts with e|e|e|e|e <;> rw [e] at tur <;> omega
  have ⟨a5,a6,a7,_⟩ := endThreshold a
  have ⟨b5,b6,b7,_⟩ := midThreshold b
  have ⟨c5,c6,c7,_⟩ := endThreshold c
  have ia := a.induced
  have ib := b.induced
  have ic := c.induced
  by_cases three : r = 3
  · rw [three] at tur
    by_cases xb : b.K = 5
    · have := a6 (triple three xb).1
      have := c6 (triple three xb).2
      have := b5 (by omega)
      omega
    have := b6 (by omega)
    have z := tips three
    by_cases xa : a.K = 5
    · by_cases pos : h = 0
      · have := z pos xa
        have := c6 (by omega)
        omega
      omega
    have := a6 (by omega)
    omega
  have two : r = 2 := by omega
  rw [two] at tur
  have zero : h = 0 := by
    by_cases xb : b.K = 6
    · obtain ⟨x,z⟩ := edge two xb
      have := a7 (by omega)
      have := c7 (by omega)
      have := b6 (by omega)
      omega
    have := a6 (by omega)
    have := b7 (by omega)
    have := c6 (by omega)
    omega
  refine ⟨two,zero,?_⟩
  have := end_line a (by omega)
  have := mid_line b (by omega)
  have := end_line c (by omega)
  have pa := pair two zero
  have sum : min 10 a.K + min 10 b.K + min 10 c.K ≤ 22 := by omega
  omega

end Erdos151.Order67.Master.Missed22
