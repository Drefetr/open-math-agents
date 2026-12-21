import order67_lean.master.PathOmit20

/-! The only possible omission at order 28 and excess 20 is a
light pair. Its three induced path degrees sum to at most 21. -/
namespace Erdos151.Order67.Master.Relaxed28
open PathRank
open private ends turanCost from order67_lean.pathrank.Drop
open private endThreshold midThreshold from order67_lean.master.PathOmit20

private theorem mid9 {r : Int} (b : Position 2 r) (hi : 9 ≤ b.K) :
    mid20 b.k + 1524*(8-b.K) ≤ 1132 := by
  have := b.minDeg
  have := b.sub
  have := b.cap
  have ks : b.k = 4 ∨ b.k = 5 ∨ b.k = 6 ∨ b.k = 7 ∨ b.k = 8 ∨
      b.k = 9 ∨ b.k = 10 ∨ b.k = 11 ∨ b.k = 12 := by omega
  rcases ks with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [mid20,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;> omega

set_option maxHeartbeats 900000 in
theorem cost {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : W+r = 25) (core : 17 ≤ W) (rr : 2 ≤ r)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 20-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 760*W-(end20 a.k + mid20 b.k + end20 c.k))
    (pair : r = 2 → h = 0 →
      (a.K = 6 → 8 ≤ b.K ∧ 7 ≤ c.K) ∧
      (c.K = 6 → 8 ≤ b.K ∧ 7 ≤ a.K) ∧
      (b.K = 6 → 8 ≤ a.K ∧ 8 ≤ c.K))
    (triple : r = 3 → b.K = 5 → 6 ≤ a.K ∧ 6 ≤ c.K)
    (edge : r = 2 → a.K = 6 → b.K ≠ 6)
    (tips : r = 3 → h = 0 → a.K = 5 → c.K ≠ 5) :
    r = 2 ∧ h = 0 ∧ a.K + b.K + c.K ≤ 21 := by
  by_cases large : 4 ≤ r
  · have ha := ends a
    have hc := ends c
    have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
      (Int.le_trans b.minDeg b.sub)
    have total : 1524 * Δ + 760 * W ≤ 1524 * 20 + a.net + b.net + c.net := by
      unfold Position.net
      omega
    have := turanCost tur large (by omega)
    omega
  have ⟨a5,a6,a7,a8⟩ := endThreshold a
  have ⟨b5,b6,b7,b8⟩ := midThreshold b
  have ⟨c5,c6,c7,c8⟩ := endThreshold c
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
  have ha := a6 (by omega)
  have hb := b6 (by omega)
  have hc := c6 (by omega)
  have zero : h = 0 := by
    by_cases xa : a.K = 6
    · have := edge two xa
      have := b7 (by omega)
      omega
    have := a7 (by omega)
    omega
  refine ⟨two,zero,?_⟩
  obtain ⟨pa,pc,pb⟩ := pair two zero
  have b9 := mid9 b
  by_cases xa : a.K = 6
  · obtain ⟨by8,cz7⟩ := pa xa
    have := b8 by8
    have := c7 cz7
    omega
  by_cases xc : c.K = 6
  · obtain ⟨by8,ax7⟩ := pc xc
    have := b8 by8
    have := a7 ax7
    omega
  by_cases xb : b.K = 6
  · have := a8 (pb xb).1
    have := c8 (pb xb).2
    omega
  have := a7 (by omega)
  have := b7 (by omega)
  have := c7 (by omega)
  omega

end Erdos151.Order67.Master.Relaxed28
