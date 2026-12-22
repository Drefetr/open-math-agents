import order67_lean.master.Cost128

/-! Bounds on induced position degrees which contradict both path prices. -/
namespace Erdos151.Order67.Master.Path125
open PathRank Fee30
open private ends from order67_lean.pathrank.Drop
open private Fee30.smallEnd Fee30.smallMid from order67_lean.master.PathCost30

def Four (a b c : Int) : Prop :=
  5 ≤ b ∧ (a ≤ 5 → 6 ≤ b) ∧ (c ≤ 5 → 6 ≤ b) ∧ (a ≤ 5 → c ≤ 5 → 7 ≤ b)

private theorem four_cost {r : Int} (a : Position 1 r) (b : Position 2 r)
    (c : Position 1 r) (s : Four a.K b.K c.K) :
    end20 a.k + 1524*(8-a.K) + (middle 176 b.k + 1524*(8-b.K)) +
      (end20 c.k + 1524*(8-c.K)) ≤ 12932 := by
  obtain ⟨lo,ab,cb,ac⟩ := s
  obtain ⟨a5,a6,_⟩ := Fee30.smallEnd a
  obtain ⟨c5,c6,_⟩ := Fee30.smallEnd c
  obtain ⟨b5,b6,b7,_⟩ := Fee30.smallMid b
  by_cases x : a.K ≤ 5
  · by_cases z : c.K ≤ 5
    · have := (b7 (ac x z)).1
      omega
    have := b6 (ab x)
    have := (c6 (by omega)).1
    omega
  have := (a6 (by omega)).1
  by_cases z : c.K ≤ 5
  · have := b6 (cb z)
    omega
  have := b5 lo
  have := (c6 (by omega)).1
  omega

theorem cost125 {r W L Δ : Int} (a : Position 1 r) (b : Position 2 r)
    (c : Position 1 r) (size : W+r = 25) (core : 17 ≤ W)
    (loss : 26-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 312+760*W-(end20 a.k + middle 176 b.k + end20 c.k))
    (four : r = 4 → 24 ≤ Δ ∧ (Δ ≤ 25 → Four a.K b.K c.K))
    (five : r = 5 → 26 ≤ Δ ∧ (Δ ≤ 27 → 5 ≤ b.K))
    (many : 6 ≤ r → 28 ≤ Δ) : r ≤ 3 := by
  have ha := ends a
  have hc := ends c
  have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
    (Int.le_trans b.minDeg b.sub)
  have total : 1524 * Δ + 760 * W ≤ 1524 * 26 + a.net + b.net + c.net := by
    unfold Position.net
    omega
  by_cases big : 6 ≤ r
  · have := many big
    omega
  by_cases second : r = 5
  · obtain ⟨lo,s⟩ := five second
    have mid := s (by omega)
    have := (Fee30.smallMid b).1 mid
    have := (Fee30.smallEnd a).1
    have := (Fee30.smallEnd c).1
    omega
  by_cases first : r = 4
  · obtain ⟨lo,s⟩ := four first
    have := four_cost a b c (s (by omega))
    omega
  omega

end Erdos151.Order67.Master.Path125
