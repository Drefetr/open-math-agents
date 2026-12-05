import Order67NineAnchorCrossCosts
import Order67NineAnchorLinkCaps

/-! The sharp aggregate affine frontier for a nine-anchor residue of order eighteen
at the effective-51, 49-edge boundary. -/

namespace Erdos151.Order67

open Finset

private theorem eighteen_tight_affine_row {p q s c : Nat}
    (hOcc : p + q ≤ 5) (hq : q ≤ 2)
    (hs : s ≤ q + nineAnchorRemainderCap (p + q))
    (hCross : nineAnchorConditionedCross 18 p q ≤ c)
    (hTwo : p = 2 → 6 ≤ c)
    (hOne : p = 1 → 0 < q → 1 ≤ c)
    (hTwoUnique : p = 2 → q = 2 → 8 ≤ c)
    (hOneUnique : p = 1 → q = 2 → 1 ≤ c) :
    71 * p + 3 * (s + q) + 12 * q ≤ 12 * c + 110 := by
  have hp : p ≤ 5 := by omega
  interval_cases p <;> interval_cases q <;>
    norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross,
      nineAnchorUniqueCross, nineAnchorRemainderCap] at * <;> omega

theorem nine_anchor_eighteen_e49_affine_frontier
    {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) (hSize : I.card = 9)
    (hPack : 29 ≤ ∑ a ∈ I, p a)
    (hLinks : 36 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hCost : (∑ a ∈ I, c a) ≤ (∑ a ∈ I, q a) + 100)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧
      s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 18 (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → 6 ≤ c a)
    (hOne : ∀ a ∈ I, p a = 1 → 0 < q a → 1 ≤ c a)
    (hTwoUnique : ∀ a ∈ I, p a = 2 → q a = 2 → 8 ≤ c a)
    (hOneUnique : ∀ a ∈ I, p a = 1 → q a = 2 → 1 ≤ c a) :
    (∑ a ∈ I, p a) = 29 ∧
      (∑ a ∈ I, q a) + 99 ≤ ∑ a ∈ I, c a ∧
      12 * (∑ a ∈ I, c a) + 990 ≤
        71 * 29 + 3 * ((∑ a ∈ I, s a) + (∑ a ∈ I, q a)) +
          12 * (∑ a ∈ I, q a) + 23 := by
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let L := (∑ a ∈ I, s a) + Q
  let C := ∑ a ∈ I, c a
  have hRow (a : V) (ha : a ∈ I) :
      71 * p a + 3 * (s a + q a) + 12 * q a ≤ 12 * c a + 110 := by
    obtain ⟨hOcc, hq, hs⟩ := hOccupied a ha
    exact eighteen_tight_affine_row hOcc hq hs (hCross a ha)
      (hTwo a ha) (hOne a ha) (hTwoUnique a ha) (hOneUnique a ha)
  have hRows := sum_le_sum hRow
  simp only [Nat.mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hRows
  rw [← Nat.mul_add] at hRows
  change 71 * P + 3 * L + 12 * Q ≤ 12 * C + 990 at hRows
  change 29 ≤ P at hPack
  change 36 ≤ L at hLinks
  change C ≤ Q + 100 at hCost
  have hPupper : P ≤ 29 := by omega
  have hP : P = 29 := by omega
  have hC : Q + 99 ≤ C := by omega
  have hSlack : 12 * C + 990 ≤ 71 * 29 + 3 * L + 12 * Q + 23 := by omega
  exact ⟨hP, hC, hSlack⟩

private theorem eighteen_tight_row_extreme_bounds {p q s c : Nat}
    (hOcc : p + q ≤ 5) (hq : q ≤ 2)
    (hs : s ≤ q + nineAnchorRemainderCap (p + q))
    (hCross : nineAnchorConditionedCross 18 p q ≤ c)
    (hTwo : p = 2 → 6 ≤ c)
    (hOne : p = 1 → 0 < q → 1 ≤ c)
    (hTwoUnique : p = 2 → q = 2 → 8 ≤ c)
    (hOneUnique : p = 1 → q = 2 → 1 ≤ c) :
    (p = 0 → 50 + 71 * p + 3 * (s + q) + 12 * q ≤ 12 * c + 110) ∧
    (p = 5 → 67 + 71 * p + 3 * (s + q) + 12 * q ≤ 12 * c + 110) := by
  have hp : p ≤ 5 := by omega
  interval_cases p <;> interval_cases q <;>
    norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross,
      nineAnchorUniqueCross, nineAnchorRemainderCap] at * <;> omega

theorem nine_anchor_eighteen_e49_private_spoke_range
    {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) (hSize : I.card = 9)
    (hPack : 29 ≤ ∑ a ∈ I, p a)
    (hLinks : 36 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hCost : (∑ a ∈ I, c a) ≤ (∑ a ∈ I, q a) + 100)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧
      s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 18 (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → 6 ≤ c a)
    (hOne : ∀ a ∈ I, p a = 1 → 0 < q a → 1 ≤ c a)
    (hTwoUnique : ∀ a ∈ I, p a = 2 → q a = 2 → 8 ≤ c a)
    (hOneUnique : ∀ a ∈ I, p a = 1 → q a = 2 → 1 ≤ c a) :
    ∀ a ∈ I, 1 ≤ p a ∧ p a ≤ 4 := by
  obtain ⟨hP, _, hSlack⟩ := nine_anchor_eighteen_e49_affine_frontier
    p q s c hSize hPack hLinks hCost hOccupied hCross hTwo hOne hTwoUnique hOneUnique
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let L := (∑ a ∈ I, s a) + Q
  let C := ∑ a ∈ I, c a
  let delta := fun a => 12 * c a + 110 - (71 * p a + 3 * (s a + q a) + 12 * q a)
  have hRow (a : V) (ha : a ∈ I) :
      71 * p a + 3 * (s a + q a) + 12 * q a ≤ 12 * c a + 110 := by
    obtain ⟨hOcc, hq, hs⟩ := hOccupied a ha
    exact eighteen_tight_affine_row hOcc hq hs (hCross a ha)
      (hTwo a ha) (hOne a ha) (hTwoUnique a ha) (hOneUnique a ha)
  have hDeltaEq :
      (∑ a ∈ I, delta a) =
        (∑ a ∈ I, (12 * c a + 110)) -
          (∑ a ∈ I, (71 * p a + 3 * (s a + q a) + 12 * q a)) := by
    unfold delta
    exact sum_tsub_distrib I (fun a ha => hRow a ha)
  have hSumU : (∑ a ∈ I, (12 * c a + 110)) = 12 * C + 990 := by
    rw [sum_add_distrib]
    have hMul : (∑ a ∈ I, 12 * c a) = 12 * C := by
      simp only [C, ← mul_sum]
    have hConst : (∑ _a ∈ I, (110 : Nat)) = 990 := by simp [hSize]
    omega
  have hSumV :
      (∑ a ∈ I, (71 * p a + 3 * (s a + q a) + 12 * q a)) =
        71 * P + 3 * L + 12 * Q := by
    simp [P, Q, L, sum_add_distrib, ← mul_sum]
  have hDeltaSum : (∑ a ∈ I, delta a) ≤ 23 := by
    rw [hDeltaEq, hSumU, hSumV]
    change 12 * C + 990 - (71 * P + 3 * L + 12 * Q) ≤ 23
    omega
  intro a ha
  have hMin := eighteen_tight_row_extreme_bounds
    (hOccupied a ha).1 (hOccupied a ha).2.1 (hOccupied a ha).2.2
    (hCross a ha) (hTwo a ha) (hOne a ha) (hTwoUnique a ha) (hOneUnique a ha)
  have hDeltaBound : delta a ≤ ∑ z ∈ I, delta z :=
    single_le_sum (f := delta) (fun _ _ => Nat.zero_le _) ha
  constructor
  · by_contra h0
    have hp0 : p a = 0 := by omega
    have h50 := hMin.1 hp0
    have hDeltaA : 50 ≤ delta a := by dsimp [delta]; omega
    have : 50 ≤ ∑ z ∈ I, delta z := hDeltaA.trans hDeltaBound
    omega
  · by_contra h5
    have hp5 : p a = 5 := by have := (hOccupied a ha).1; omega
    have h67 := hMin.2 hp5
    have hDeltaA : 67 ≤ delta a := by dsimp [delta]; omega
    have : 67 ≤ ∑ z ∈ I, delta z := hDeltaA.trans hDeltaBound
    omega

private theorem eighteen_tight_row_base {p q s c : Nat}
    (hOcc : p + q ≤ 5) (hq : q ≤ 2)
    (hs : s ≤ q + nineAnchorRemainderCap (p + q))
    (hCross : nineAnchorConditionedCross 18 p q ≤ c)
    (hTwo : p = 2 → 6 ≤ c)
    (hOneThree : p = 1 → 0 < q → 3 ≤ c)
    (hTwoSeven : p = 2 → 0 < q → 7 ≤ c)
    (hTwoUnique : p = 2 → q = 2 → 8 ≤ c) :
    5 * p + q ≤ c + 5 := by
  have hp : p ≤ 5 := by omega
  interval_cases p <;> interval_cases q <;>
    norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross,
      nineAnchorUniqueCross, nineAnchorRemainderCap] at * <;> omega

/-- Exact row ledger at the 49-edge, effective-51 order-eighteen boundary. -/
theorem nine_anchor_eighteen_e49_exact_rows
    {V : Type*} [DecidableEq V] {I : Finset V}
    (p q s c : V → Nat) (hSize : I.card = 9)
    (hPack : 29 ≤ ∑ a ∈ I, p a)
    (hLinks : 36 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a))
    (hCost : (∑ a ∈ I, c a) ≤ (∑ a ∈ I, q a) + 100)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧
      s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross 18 (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → 6 ≤ c a)
    (hOneThree : ∀ a ∈ I, p a = 1 → 0 < q a → 3 ≤ c a)
    (hTwoSeven : ∀ a ∈ I, p a = 2 → 0 < q a → 7 ≤ c a)
    (hTwoUnique : ∀ a ∈ I, p a = 2 → q a = 2 → 8 ≤ c a) :
    (∑ a ∈ I, c a) = (∑ a ∈ I, q a) + 100 ∧
      (I.filter fun a => p a = 1).card ≤ 2 ∧
      (∃ a ∈ I, p a = 3) ∧
      (∀ a ∈ I, p a = 1 ∨ (p a = 3 ∧ c a = 10) ∨ (p a = 4 ∧ s a ≤ 2)) := by
  let P := ∑ a ∈ I, p a
  let Q := ∑ a ∈ I, q a
  let C := ∑ a ∈ I, c a
  have hOne (a : V) (ha : a ∈ I) : p a = 1 → 0 < q a → 1 ≤ c a := by
    intro hp hq
    have h := hOneThree a ha hp hq
    omega
  have hRange := nine_anchor_eighteen_e49_private_spoke_range p q s c hSize hPack
    hLinks hCost hOccupied hCross hTwo (fun a ha => hOne a ha)
    (fun a ha => hTwoUnique a ha)
    (fun a ha hp hq => by have h := hOneThree a ha hp (by omega); omega)
  obtain ⟨hP, _, _⟩ := nine_anchor_eighteen_e49_affine_frontier p q s c hSize hPack
    hLinks hCost hOccupied hCross hTwo (fun a ha => hOne a ha)
    (fun a ha hp hq => hTwoUnique a ha hp hq)
    (fun a ha hp hq => by have h := hOneThree a ha hp (by omega); omega)
  change P = 29 at hP
  have hBase (a : V) (ha : a ∈ I) : 5 * p a + q a ≤ c a + 5 := by
    obtain ⟨hOcc, hq, hs⟩ := hOccupied a ha
    exact eighteen_tight_row_base hOcc hq hs (hCross a ha) (hTwo a ha)
      (hOneThree a ha) (hTwoSeven a ha) (hTwoUnique a ha)
  have hBaseSum : 5 * P + Q ≤ C + 45 := by
    have h := sum_le_sum hBase
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at h
    change 5 * P + Q ≤ C + 9 * 5 at h
    norm_num at h
    exact h
  have hC : C = Q + 100 := by
    change C ≤ Q + 100 at hCost
    omega
  have hBaseEq (a : V) (ha : a ∈ I) : c a + 5 = 5 * p a + q a := by
    let slack := fun z => c z + 5 - (5 * p z + q z)
    have hsNonneg (z : V) (hz : z ∈ I) : 0 ≤ slack z := by
      dsimp [slack]
      omega
    have hsSum : (∑ z ∈ I, slack z) = 0 := by
      unfold slack
      rw [sum_tsub_distrib I (fun z hz => hBase z hz)]
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize]
      change C + 45 - (5 * P + Q) = 0
      rw [hC]
      omega
    have hsOne := single_le_sum (f := slack) (fun z hz => hsNonneg z hz) ha
    rw [hsSum] at hsOne
    dsimp [slack] at hsOne
    have hb := hBase a ha
    omega
  have hProfile (a : V) (ha : a ∈ I) :
      p a = 1 ∨ (p a = 3 ∧ c a = 10) ∨ (p a = 4 ∧ s a ≤ 2) := by
    have hpLo := (hRange a ha).1
    have hpHi := (hRange a ha).2
    have hq := (hOccupied a ha).2.1
    have hOcc := (hOccupied a ha).1
    have hEq := hBaseEq a ha
    by_cases hp1 : p a = 1
    · exact Or.inl hp1
    · by_cases hp2 : p a = 2
      · have hq0 : q a = 0 := by
          by_contra hq0
          have hqle := (hOccupied a ha).2.1
          by_cases hq1 : q a = 1
          · have heq := hEq
            rw [hp2, hq1] at heq
            have hc := hTwoSeven a ha hp2 (by omega)
            omega
          · have hq2 : q a = 2 := by omega
            have heq := hEq
            rw [hp2, hq2] at heq
            have hc := hTwoSeven a ha hp2 (by omega)
            have hu := hTwoUnique a ha hp2 hq2
            omega
        have heq := hEq
        rw [hp2, hq0] at heq
        have hc := hTwo a ha hp2
        omega
      · by_cases hp3 : p a = 3
        · have hq0 : q a = 0 := by
            by_contra hq0
            have hqle := (hOccupied a ha).2.1
            by_cases hq1 : q a = 1
            · have heq := hEq
              rw [hp3, hq1] at heq
              have hc := hCross a ha
              rw [hp3, hq1] at hc
              norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross,
                nineAnchorUniqueCross] at hc
              omega
            · have hq2 : q a = 2 := by omega
              have heq := hEq
              rw [hp3, hq2] at heq
              have hc := hCross a ha
              rw [hp3, hq2] at hc
              norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross,
                nineAnchorUniqueCross] at hc
              omega
          right; left
          constructor
          · exact hp3
          · rw [hp3, hq0] at hEq
            omega
        · have hp4 : p a = 4 := by omega
          right; right
          refine ⟨hp4, ?_⟩
          have hqSmall : q a ≤ 1 := by omega
          have hs := (hOccupied a ha).2.2
          rw [hp4] at hs
          interval_cases q a <;>
            norm_num [nineAnchorRemainderCap] at * <;> omega
  have hProfileAll : ∀ a ∈ I, p a = 1 ∨ (p a = 3 ∧ c a = 10) ∨ (p a = 4 ∧ s a ≤ 2) :=
    fun a ha => hProfile a ha
  let A := I.filter fun a => p a = 1
  let B := I.filter fun a => p a = 4
  have hIndicator (r : Nat) : (∑ a ∈ I, if p a = r then 1 else 0) =
      (I.filter fun a => p a = r).card := by
    rw [← sum_filter]
    simp
  have hA (a : V) (ha : a ∈ I) : p a + 2 * (if p a = 1 then 1 else 0) =
      3 + (if p a = 4 then 1 else 0) := by
    rcases hProfile a ha with hp1 | ⟨hp3, _⟩ | ⟨hp4, _⟩
    · simp [hp1]
    · simp [hp3]
    · simp [hp4]
  have hCount : P + 2 * A.card = 27 + B.card := by
    have h := sum_congr rfl hA
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at h
    rw [hIndicator 1, hIndicator 4] at h
    change P + 2 * A.card = 3 * 9 + B.card at h
    norm_num at h
    exact h
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    have hpA := (mem_filter.mp hxA).2
    have hpB := (mem_filter.mp hxB).2
    omega
  have hSub : A ∪ B ⊆ I := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hx).1
  have hAB : A.card + B.card ≤ 9 := by
    have hCard := card_le_card hSub
    rw [card_union_of_disjoint hDis, hSize] at hCard
    exact hCard
  have hAcount : A.card ≤ 2 := by
    change P + 2 * A.card = 27 + B.card at hCount
    rw [hP] at hCount
    omega
  have hExists : ∃ a ∈ I, p a = 3 := by
    by_contra hNone
    have hUnion : A ∪ B = I := by
      ext x
      by_cases hx : x ∈ I
      · constructor
        · intro _; exact hx
        · intro _
          rcases hProfile x hx with hp1 | ⟨hp3, _⟩ | ⟨hp4, _⟩
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx, hp1⟩))
          · exact False.elim (hNone ⟨x, hx, hp3⟩)
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx, hp4⟩))
      · simp [A, B, hx]
    have hEqCard : A.card + B.card = 9 := by
      have h := card_union_of_disjoint hDis
      rw [hUnion, hSize] at h
      exact h.symm
    change P + 2 * A.card = 27 + B.card at hCount
    rw [hP] at hCount
    omega
  exact ⟨hC, hAcount, hExists, hProfileAll⟩
end Erdos151.Order67
