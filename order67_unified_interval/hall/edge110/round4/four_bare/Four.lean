import Std

/- Integer consequences of the graph arguments. The hypotheses below
   are the interfaces to the paper proofs and finite searches. -/
namespace FourBare

-- The two neighbourhoods have union inside the complement of a third.
theorem overlap (dx dz da h : Int)
    (x : dx ≥ 9) (z : dz ≥ 9) (a : da ≥ 10)
    (room : dx + dz - h ≤ 25 - da) : h ≥ 3 := by omega

-- Lower bound on usable private vertices when at most 16 contacts occur.
theorem privateCount (z m n p b usable : Int)
    (hz : 9 ≤ z) (hm : 0 ≤ m) (hn : n = z + m) (cap : n ≤ 10)
    (singles : p ≥ 2 * (25 - z) - 16) (keep : usable ≥ p - m - (4 - b)) :
    m ≤ 1 ∧ ((n = 9 ∧ usable ≥ 12 + b) ∨ (n = 10 ∧ usable ≥ 10 + b)) := by
  omega

-- Work in units of 1/4 for the pure exterior.
theorem deficientPure (charge fee : Int) (row : charge ≥ 11 * (96 - 2 * 42))
    (centre : fee ≥ 4 * 15) (budget : charge ≤ 4 * 43 - fee) : False := by omega

theorem deficientMixed (k j charge : Int) (degree : j ≥ 5)
    (linear : charge ≥ 102 * j - 90 + 300)
    (large : charge ≥ 210 * k - 690 + 300)
    (budget : charge + 78 * (14 - k) ≤ 1248) : False := by omega

theorem saturatedMixed (m c n : Int) (many : n ≥ 15)
    (cut : (m = 1 ∧ c ≥ 5) ∨ (m = 2 ∧ c ≥ 9) ∨ (m ≥ 3 ∧ c ≥ 3*m + 2))
    (budget : 78*n + 102*c - 168*m + (if m = 1 then 300 else 0) ≤ 1698) :
    False := by
  split at budget <;> omega

theorem saturatedCounts (n empty one two large extra : Int)
    (hn : 15 ≤ n) (he : empty ≥ 0) (hl : large ≥ 0)
    (hx : large = 0 → extra = 0)
    (budget : 11*n + 8*empty + 25*large ≤ 4*43)
    (population : empty + one + two + n = 42)
    (slots : one + 2*two + 3*n + extra = 97) :
    n = 15 ∧ empty = 0 ∧ one = 2 ∧ two = 25 ∧ large = 0 := by
  have h₁ : n = 15 := by omega
  have h₂ : large = 0 := by omega
  have h₃ : empty = 0 := by omega
  have h₄ := hx h₂
  omega

-- Clear all denominators in the incidence certificate by multiplying by 180.
theorem incidence (charge : Int)
    (centres : charge ≥ -5*25 - 11*28 + 29*2 + 19*50)
    (exterior : charge ≤ 180*43 - 45*11*15) : False := by omega

end FourBare
