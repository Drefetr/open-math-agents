import order67_lean.master.PathRank30

/-! At order thirty the first line rules out every total induced path
degree above 22 in a light pair. For a pair containing a heavy vertex
use the second line when both endpoints may have degree six. -/
namespace Erdos151.Order67.Master.Fee30
open PathRank
open private ends from order67_lean.pathrank.Drop

private theorem smallEnd {r : Int} (a : Position 1 r) :
    let t := end20 a.k + 1524*(8-a.K)
    let u := left a.k + 1524*(8-a.K)
    t ≤ 5176 ∧ (6 ≤ a.K → t ≤ 3980 ∧ u ≤ 3913) ∧
    (7 ≤ a.K → t ≤ 3020) ∧ (8 ≤ a.K → t ≤ 2060) ∧ (9 ≤ a.K → t ≤ 1336) := by
  have := a.minDeg
  have := a.sub
  have := a.cap
  have ks : a.k = 5 ∨ a.k = 6 ∨ a.k = 7 ∨ a.k = 8 ∨ a.k = 9 ∨
      a.k = 10 ∨ a.k = 11 ∨ a.k = 12 := by omega
  dsimp only
  rcases ks with h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [end20,left,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;>
    omega

private theorem smallMid {r : Int} (b : Position 2 r) :
    let t := middle 176 b.k + 1524*(8-b.K)
    let u := middle 221 b.k + 1524*(8-b.K)
    (5 ≤ b.K → t ≤ 4852) ∧ (6 ≤ b.K → t ≤ 3716) ∧
    (7 ≤ b.K → t ≤ 2580 ∧ u ≤ 2310) ∧ (8 ≤ b.K → t ≤ 1680) ∧
    (9 ≤ b.K → t ≤ 780) ∧ (10 ≤ b.K → t ≤ 116) := by
  have := b.minDeg
  have := b.sub
  have := b.cap
  have ks : b.k = 4 ∨ b.k = 5 ∨ b.k = 6 ∨ b.k = 7 ∨ b.k = 8 ∨ b.k = 9 ∨
      b.k = 10 ∨ b.k = 11 ∨ b.k = 12 := by omega
  dsimp only
  rcases ks with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [middle,Int.reduceSub,Int.reducePow,Int.reduceDiv,Int.reduceAdd,Int.reduceMul] <;>
    omega

private theorem onlyLight {a b c A B C : Int} (total : 7120 ≤ A+B+C)
    (a6 : 6 ≤ a) (b6 : 6 ≤ b) (c6 : 6 ≤ c)
    (la : A ≤ 3980) (lb : B ≤ 3716) (lc : C ≤ 3980)
    (a7 : 7 ≤ a → A ≤ 3020) (a8 : 8 ≤ a → A ≤ 2060) (a9 : 9 ≤ a → A ≤ 1336)
    (b7 : 7 ≤ b → B ≤ 2580) (b8 : 8 ≤ b → B ≤ 1680) (b9 : 9 ≤ b → B ≤ 780)
    (b10 : 10 ≤ b → B ≤ 116)
    (c7 : 7 ≤ c → C ≤ 3020) (c8 : 8 ≤ c → C ≤ 2060) (c9 : 9 ≤ c → C ≤ 1336)
    (pair : (a = 6 → 8 ≤ b ∧ 7 ≤ c) ∧ (c = 6 → 8 ≤ b ∧ 7 ≤ a) ∧
      (b = 6 → 8 ≤ a ∧ 8 ≤ c)) : a+b+c ≤ 22 := by
  by_cases x : a = 6
  · have := pair.1 x
    have := c7 (by omega)
    have := b8 (by omega)
    omega
  by_cases z : c = 6
  · have := pair.2.1 z
    have := a7 (by omega)
    have := b8 (by omega)
    omega
  by_cases y : b = 6
  · have := a8 (pair.2.2 y).1
    have := c8 (pair.2.2 y).2
    omega
  have := a7 (by omega)
  have := b7 (by omega)
  have := c7 (by omega)
  omega

set_option maxHeartbeats 1200000 in
theorem cost30 {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : W+r = 27) (core : 17 ≤ W) (rr : 2 ≤ r)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 22-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 312+760*W-(end20 a.k + middle 176 b.k + end20 c.k))
    (other : 1524*L ≥ 312+760*W-(left a.k + middle 221 b.k + left c.k))
    (pair : r = 2 → h = 0 →
      (a.K = 6 → 8 ≤ b.K ∧ 7 ≤ c.K) ∧
      (c.K = 6 → 8 ≤ b.K ∧ 7 ≤ a.K) ∧
      (b.K = 6 → 8 ≤ a.K ∧ 8 ≤ c.K))
    (triple : r = 3 → m = 3 → 6 ≤ a.K ∧ 6 ≤ b.K ∧ 6 ≤ c.K)
    (edge : r = 2 → b.K = 6 → a.K ≠ 6 ∧ c.K ≠ 6)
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
  have ⟨a5,a6,a7,a8,a9⟩ := smallEnd a
  have ⟨b5,b6,b7,b8,b9,b10⟩ := smallMid b
  have ⟨c5,c6,c7,c8,c9⟩ := smallEnd c
  have ia := a.induced
  have ib := b.induced
  have ic := c.induced
  by_cases three : r = 3
  · rw [three] at tur
    have := b5 (by omega)
    by_cases hm : m = 3
    · have h := triple three hm
      have := a6 h.1
      have := b6 h.2.1
      have := c6 h.2.2
      omega
    omega
  have two : r = 2 := by omega
  rw [two] at tur
  have ha := a6 (by omega)
  have hb := b6 (by omega)
  have hc := c6 (by omega)
  have zero : h = 0 := by
    by_cases xb : b.K = 6
    · obtain ⟨x,z⟩ := edge two xb
      have := a7 (by omega)
      have := c7 (by omega)
      omega
    have := b7 (by omega)
    omega
  refine ⟨two,zero,?_⟩
  exact onlyLight (by omega) (by omega) (by omega) (by omega) ha.1 hb hc.1
    a7 a8 a9 (fun t => (b7 t).1) b8 b9 b10 c7 c8 c9 (pair two zero)

end Erdos151.Order67.Master.Fee30
