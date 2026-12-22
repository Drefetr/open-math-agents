import order67_lean.master.Drop128

/-! At order 29 and excess at most 24, three omissions would need
more path gain than the two endpoints and the middle can supply. -/
namespace Erdos151.Order67.Master.Path128
open PathRank Fee30
open private ends from order67_lean.pathrank.Drop
open private Fee30.smallEnd Fee30.smallMid from order67_lean.master.PathCost30

private theorem many {r W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : W+r = 26) (core : 17 ≤ W)
    (loss : 24-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (drop : 4 ≤ r → (if r ≤ 5 then 24 else 26) ≤ Δ) :
    r ≤ 3 := by
  have ha := ends a
  have hc := ends c
  have hb : b.net ≤ 6354 := b.bound (j := 4) (by decide) (by decide)
    (Int.le_trans b.minDeg b.sub)
  have total : 1524 * Δ + 760 * W ≤ 1524 * 24 + a.net + b.net + c.net := by
    unfold Position.net
    omega
  by_cases large : 4 ≤ r
  · have := drop large
    split at this <;> omega
  omega

def Trip (m h K : Int) : Prop :=
  (m = 3 → 6 ≤ K) ∧ (m = 3 → h = 0 → 7 ≤ K) ∧ (m = 2 → h = 0 → 6 ≤ K)

theorem cost {r h m W L Δ : Int} (a : Position 1 r) (b : Position 2 r) (c : Position 1 r)
    (size : W+r = 26) (core : 17 ≤ W)
    (heavy : 0 ≤ h) (internal : 8*r+2*h-2*m ≤ Δ) (tur : 3*m ≤ r*r)
    (loss : 24-Δ ≥ L+(a.K-8)+(b.K-8)+(c.K-8))
    (rank : 1524*L ≥ 760*W-(a.g+b.g+c.g))
    (sharp : 1524*L ≥ 312+760*W-(end20 a.k + middle 176 b.k + end20 c.k))
    (drop : 4 ≤ r → (if r ≤ 5 then 24 else 26) ≤ Δ)
    (cases : r = 3 → Trip m h a.K ∧ Trip m h b.K ∧ Trip m h c.K ∧
      (a.K = 5 → b.K = 5 → m = 0)) :
    r ≤ 2 := by
  have t := many a b c size core loss rank drop
  by_cases three : r = 3
  · have ⟨a5,a6,a7,_,_⟩ := Fee30.smallEnd a
    have ⟨_,_,c7,_,_⟩ := Fee30.smallEnd c
    have ⟨b5,b6,b7,_,_,_⟩ := Fee30.smallMid b
    have ⟨c5,c6,_,_,_⟩ := Fee30.smallEnd c
    have ia := a.induced
    have ib := b.induced
    have ic := c.induced
    have bb := b5 (by omega)
    obtain ⟨⟨u,v,w⟩,⟨x,y,z⟩,⟨i,j,k⟩,l⟩ := cases three
    rw [three] at tur
    by_cases all : m = 3
    · by_cases light : h = 0
      · have := a7 (v all light)
        have := (b7 (y all light)).1
        have := c7 (j all light)
        omega
      have := (a6 (u all)).1
      have := b6 (x all)
      have := (c6 (i all)).1
      omega
    by_cases two : m = 2 ∧ h = 0
    · have := (a6 (w two.1 two.2)).1
      have := b6 (z two.1 two.2)
      have := (c6 (k two.1 two.2)).1
      omega
    by_cases one : 6 ≤ a.K
    · have := (a6 one).1
      omega
    by_cases mid : 6 ≤ b.K
    · have := b6 mid
      omega
    have := l (by omega) (by omega)
    omega
  omega

end Erdos151.Order67.Master.Path128
