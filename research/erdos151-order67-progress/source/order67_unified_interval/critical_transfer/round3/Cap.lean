import Std

/-! The graph inequalities and local table checks are hypotheses.
    Arithmetic for the 25-position induced marked cap. -/
namespace Order67.Round3

theorem exterior (triples larger : Nat)
    (ramsey : 3 * triples + 25 * 15 ≤ 25 * (triples + larger)) :
    1573 ≤ 88 * triples + 165 * larger := by
  by_cases h : triples + larger ≥ 18
  · omega
  · by_cases h' : triples + larger = 17
    · omega
    · omega

theorem induced (edges bare triples larger slack : Nat)
    (initial : 607 * (2 * edges + 2 * bare) + 397 * slack ≤
      17807 + 607 * 200 + 200 * bare)
    (ramsey : bare = 0 → 3 * triples + 25 * 15 ≤ 25 * (triples + larger))
    (price : bare = 0 → 665 * (2 * edges) + 455 * slack +
      88 * triples + 165 * larger ≤ 25 * 715 + 42 * 55 + 665 * 200) :
    edges ≤ 113 := by
  by_cases h : bare = 0
  · have h1 := exterior triples larger (ramsey h)
    have h2 := price h
    omega
  · omega

theorem boundary (witness union marked : Nat)
    (sub : witness ≤ union) (inc : union ≤ marked) (cap : marked ≤ 113) :
    witness ≤ 113 ∧ union ≤ 113 ∧
    (witness = 113 → witness = union ∧ union = marked) := by
  omega

theorem outside (highs support extra : Nat)
    (h : 33 ≤ highs) (n : 25 ≤ support) (k : extra ≤ 2) :
    67 - highs - support + extra < 25 := by omega

theorem transition (weight contacts r z cost need : Nat)
    (lost : contacts + cost ≤ weight + r*z)
    (size : r+z ≤ 4) (reverse : need ≤ r) :
    need + z ≤ 4 ∧ contacts + cost ≤ weight + (4-z)*z := by
  have le : r ≤ 4-z := by omega
  exact ⟨by omega, Nat.le_trans lost (Nat.add_le_add_left (Nat.mul_le_mul_right z le) weight)⟩

theorem top (edges bare highContacts slack : Nat)
    (initial : 607 * (2 * edges + 2 * bare) + 397 * slack ≤
      17807 + 607 * 200 + 200 * bare)
    (seven : bare ≤ 1 → 20 ≤ highContacts)
    (price : bare ≤ 1 → 665 * (2 * edges + 2 * bare) + 455 * slack +
      88 * highContacts ≤ 25 * 715 + 42 * 55 + 665 * 200 + 168 * bare)
    (large : 113 ≤ edges) :
    edges = 113 ∧ bare = 0 ∧ slack ≤ 2 := by
  have h : bare ≤ 1 := by omega
  have h1 := seven h
  have h2 := price h
  omega

end Order67.Round3

namespace Order67.Round3

theorem ceiling111 (edges bare slack N : Nat)
    (initial : 607 * (2 * edges + 2 * bare) + 397 * slack ≤
      17807 + 607 * 200 + 200 * bare)
    (prices : bare ≤ 3 → 660 * (2 * edges + 2 * bare) + 450 * slack +
      78 * N ≤ 19770 + 120 * bare + 660 * 200)
    (eight : bare ≤ 3 → 15 ≤ N)
    (seven : bare ≤ 1 → 20 ≤ N)
    (contact : bare ≤ 1 → 112 ≤ edges → N ≤ 19)
    (two : bare = 2 → 112 ≤ edges → N ≥ 20) :
    edges ≤ 111 := by
  by_cases hi : 112 ≤ edges
  · have small : bare ≤ 3 := by omega
    have price := prices small
    have floorN := eight small
    by_cases low : bare ≤ 1
    · have a := seven low
      have b := contact low hi
      omega
    · have h : bare = 2 := by omega
      have hn := two h hi
      omega
  · omega

end Order67.Round3
