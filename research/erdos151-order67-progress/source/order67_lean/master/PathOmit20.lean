import order67_lean.master.PathBill20

/-! Four degree thresholds suffice for the short omissions. With ten
omissions use the additional deletion of the prescribed middle. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open private ends turanCost sparseCost from order67_lean.pathrank.Drop

private theorem endThreshold {r : Int} (a : Position 1 r) :
    let net := end20 a.k + 1524*(8-a.K)
    net ≤ 5176 ∧ (6 ≤ a.K → net ≤ 3980) ∧
      (7 ≤ a.K → net ≤ 3020) ∧ (8 ≤ a.K → net ≤ 2060) := by
  have := a.minDeg
  have := a.sub
  have := a.cap
  have ks : a.k = 5 ∨ a.k = 6 ∨ a.k = 7 ∨ a.k = 8 ∨ a.k = 9 ∨
      a.k = 10 ∨ a.k = 11 ∨ a.k = 12 := by omega
  dsimp only
  rcases ks with h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [end20,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;> omega

private theorem midThreshold {r : Int} (b : Position 2 r) :
    let net := mid20 b.k + 1524*(8-b.K)
    (5 ≤ b.K → net ≤ 5028) ∧ (6 ≤ b.K → net ≤ 3936) ∧
      (7 ≤ b.K → net ≤ 2844) ∧ (8 ≤ b.K → net ≤ 1988) := by
  have := b.minDeg
  have := b.sub
  have := b.cap
  have ks : b.k = 4 ∨ b.k = 5 ∨ b.k = 6 ∨ b.k = 7 ∨ b.k = 8 ∨ b.k = 9 ∨
      b.k = 10 ∨ b.k = 11 ∨ b.k = 12 := by omega
  dsimp only
  rcases ks with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [mid20,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;> omega

private theorem few20 {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : 26 ≤ W+r) (rr : r = 2 ∨ r = 3)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 20-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(end20 a.k + mid20 b.k + end20 c.k))
    (pair : r = 2 → h = 0 →
      (a.K = 6 → 8 ≤ b.K ∧ 7 ≤ c.K) ∧
      (c.K = 6 → 8 ≤ b.K ∧ 7 ≤ a.K) ∧
      (b.K = 6 → 8 ≤ a.K ∧ 8 ≤ c.K))
    (triple : r = 3 → b.K = 5 → 6 ≤ a.K ∧ 6 ≤ c.K) : False := by
  have ⟨a5,a6,a7,a8⟩ := endThreshold a
  have ⟨b5,b6,b7,b8⟩ := midThreshold b
  have ⟨c5,c6,c7,c8⟩ := endThreshold c
  have ia := a.induced
  have ib := b.induced
  have ic := c.induced
  rcases rr with two | three
  · rw [two] at tur
    have ha := a6 (by omega)
    have hb := b6 (by omega)
    have hc := c6 (by omega)
    have zero : h = 0 := by omega
    obtain ⟨pa,pc,pb⟩ := pair two zero
    by_cases xa : a.K = 6
    · have := b8 (pa xa).1
      have := c7 (pa xa).2
      omega
    by_cases xc : c.K = 6
    · have := b8 (pc xc).1
      have := a7 (pc xc).2
      omega
    by_cases xb : b.K = 6
    · have := a8 (pb xb).1
      have := c8 (pb xb).2
      omega
    have := a7 (by omega)
    have := b7 (by omega)
    have := c7 (by omega)
    omega
  rw [three] at tur
  by_cases xb : b.K = 5
  · have := a6 (triple three xb).1
    have := c6 (triple three xb).2
    have := b5 (by omega)
    omega
  have := b6 (by omega)
  omega

theorem drop20 {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : 26 ≤ W+r) (core : 16 ≤ W) (rr : 2 ≤ r ∧ r ≤ 11)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 20-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 760*W-(end20 a.k + mid20 b.k + end20 c.k))
    (pair : r = 2 → h = 0 →
      (a.K = 6 → 8 ≤ b.K ∧ 7 ≤ c.K) ∧
      (c.K = 6 → 8 ≤ b.K ∧ 7 ≤ a.K) ∧
      (b.K = 6 → 8 ≤ a.K ∧ 8 ≤ c.K))
    (triple : r = 3 → b.K = 5 → 6 ≤ a.K ∧ 6 ≤ c.K)
    (light : 9 ≤ r → h ≤ 1 → ∃ j : Int, m ≤ j + h*(r-h) ∧ 16*j ≤ (2*(r-h)+1)*(2*(r-h)+1))
    (ten : r = 10 → 22 ≤ Δ ∧ 24 ≤ Δ + 2*b.K-8)
    (eleven : r = 11 → 24 ≤ Δ) : False := by
  by_cases few : r ≤ 3
  · exact few20 a b c size (by omega) heavy internal tur loss sharp pair triple
  have ha := ends a
  have hc := ends c
  have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
    (Int.le_trans b.minDeg b.sub)
  have total : 1524 * Δ + 760 * W ≤ 1524 * 20 + a.net + b.net + c.net := by
    unfold Position.net
    omega
  have limit : Δ ≤ 22 := by omega
  by_cases large : r = 10
  · have h := ten large
    have mid : b.net ≤ 5556 := b.bound (j := 5) (by decide) (by decide) (by omega)
    omega
  by_cases nine : r = 9
  · have := sparseCost (.inl nine) heavy tur (by omega) (light (by omega))
    omega
  have := turanCost tur (by omega) (by omega)
  omega

end Erdos151.Order67.Master
