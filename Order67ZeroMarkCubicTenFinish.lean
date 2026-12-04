import Order67ZeroMarkCubicTen
import Order67ZeroMarkCubicTenAmbient

/-! Bridge exact centered rank to the deficit and raw budgets used in the
abstract cubic-X contradiction. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- The three opposite Q highs each spend three of the eleven available
spoke-deficit units; the three outside highs therefore spend at most two. -/
theorem zero_mark_cubic_split_deficit
    (B S : Finset (Fin n)) (spoke : Fin n → Nat)
    (hDisj : Disjoint B S) (hBCard : B.card = 3)
    (hBSpoke : ∀ b ∈ B, spoke b = 4)
    (hBudget : (∑ i ∈ B ∪ S, (7 - spoke i)) ≤ 11) :
    (∑ i ∈ S, (7 - spoke i)) ≤ 2 := by
  have hB : (∑ i ∈ B, (7 - spoke i)) = 9 := by
    calc
      _ = ∑ _i ∈ B, (3 : Nat) := by
        apply sum_congr rfl
        intro i hi
        rw [hBSpoke i hi]
      _ = 9 := by simp [hBCard]
  rw [sum_union hDisj, hB] at hBudget
  omega

open Classical in
/-- With three grade-ten opposite highs and three lower-grade outsiders,
the X-row raw sum is at most 77. -/
theorem zero_mark_cubic_x_raw_cap
    (B S : Finset (Fin n)) (grade : Fin n → Nat)
    (hDisj : Disjoint B S) (hBCard : B.card = 3) (hSCard : S.card = 3)
    (hBGrade : ∀ b ∈ B, grade b = 10) (hSGrade : ∀ s ∈ S, grade s ≤ 9) :
    (∑ i ∈ B ∪ S, grade i) + 20 ≤ 77 := by
  have hB : (∑ i ∈ B, grade i) = 30 := by
    calc
      _ = ∑ _i ∈ B, (10 : Nat) := sum_congr rfl hBGrade
      _ = 30 := by simp [hBCard]
  have hS : (∑ i ∈ S, grade i) ≤ 27 := by
    calc
      _ ≤ ∑ _i ∈ S, (9 : Nat) := sum_le_sum hSGrade
      _ = 27 := by simp [hSCard]
  rw [sum_union hDisj, hB]
  omega

open Classical in
/-- An outsider adjacent to all three side vertices cannot have seven low
spokes when total bare grade is at most ten and (10,7) is absent. -/
theorem zero_mark_cubic_universal_deficit
    (H : Finset (Fin n)) (u : Fin n) (grade spoke : Fin n → Nat)
    (hHCard : H.card = 3) (hUniversal : ∀ x ∈ H, G.Adj x u)
    (hSplit : grade u = spoke u + cycleContacts G univ u)
    (hMax : grade u ≤ 10) (hNoTenSeven : grade u = 10 → spoke u ≤ 6) :
    1 ≤ 7 - spoke u := by
  have hSub : H ⊆ univ.filter (G.Adj u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (hUniversal x hx).symm⟩
  have hCount := card_le_card hSub
  change H.card ≤ cycleContacts G univ u at hCount
  by_contra hNot
  have hSpoke : 7 ≤ spoke u := by omega
  have hTen : grade u = 10 := by omega
  have h := hNoTenSeven hTen
  omega

open Classical in
/-- The ambient rank theorem supplies the exact X support and the two-unit
outside deficit budget once the six old highs split as B plus S. -/
theorem zero_mark_cubic_ambient_x_deficit
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spoke : Fin 14 → Nat) {I K : Finset (Fin n)} {x : Fin 14} {m : Nat}
    (B S : Finset (Fin 14))
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spoke i)
    (hI : I.card = 10) (hSix : (neighbors x).card = 6)
    (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hThree : 3 ≤ ((neighbors x).filter fun i => grade i = 10).card)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hZeroMark : ∀ i, spoke i ≤ 7)
    (hNoFive : ∀ i, grade i = 10 → spoke i ≤ 4) (hm : m ≤ 2)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ z ∈ univ \ K, min (bareContacts G K z) 2)
    (hParts : neighbors x = B ∪ S) (hDisj : Disjoint B S)
    (hBCard : B.card = 3) (hBSpoke : ∀ b ∈ B, spoke b = 4) :
    m = 0 ∧ highLabels e K = B ∪ S ∧
      (∑ i ∈ S, (7 - spoke i)) ≤ 2 := by
  obtain ⟨hm0, hLabels, _, _, hBudget⟩ := zero_mark_three_old_tens_force_x
    e neighbors grade spoke hBare hGrade hSpoke hI hSix hOld hThree hInd hChain
    hLow hZeroMark hNoFive hm hFloor
  rw [hParts] at hLabels hBudget
  exact ⟨hm0, hLabels, zero_mark_cubic_split_deficit B S spoke hDisj hBCard hBSpoke hBudget⟩

end Erdos151.Order67
