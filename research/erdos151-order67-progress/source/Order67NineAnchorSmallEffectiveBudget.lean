import Order67NineAnchorFiftyArithmetic

/-! Edge budgets at effective sum 51 and residue orders seventeen and eighteen. -/
namespace Erdos151.Order67

open Finset

/-- Parameters of an affine bound on the contribution of one anchor. -/
structure NineAnchorSmallBudget where
  order : Nat
  scale : Nat
  privateWeight : Nat
  linkWeight : Nat
  offset : Nat
  twoCost : Nat
  oneUniqueCost : Nat
  edgeCap : Nat

def nineAnchorSmallBudgets (i : Fin 7) : NineAnchorSmallBudget :=
  match i.val with
  | 0 => ⟨17, 1, 16, 3, 56, 0, 0, 46⟩
  | 1 => ⟨17, 4, 37, 5, 102, 3, 0, 43⟩
  | 2 => ⟨17, 2, 13, 1, 26, 4, 0, 42⟩
  | 3 => ⟨18, 1, 7, 0, 13, 0, 0, 56⟩
  | 4 => ⟨18, 1, 6, 0, 9, 3, 0, 52⟩
  | 5 => ⟨18, 2, 11, 0, 14, 4, 0, 50⟩
  | _ => ⟨18, 12, 71, 3, 110, 5, 1, 49⟩

private def smallBudgetCross (profile : NineAnchorSmallBudget) (p q : Nat) : Nat :=
  max (nineAnchorConditionedCross profile.order p q)
    (max (if p = 2 then max profile.twoCost (if q = 2 then profile.order - 10 else 0) else 0)
      (if p = 1 ∧ 0 < q then max profile.oneUniqueCost (if q = 2 then profile.order - 17 else 0) else 0))

private theorem small_budget_affine : ∀ (i : Fin 7) (p : Fin 6) (q : Fin 3),
    p.val + q.val ≤ 5 →
    let profile := nineAnchorSmallBudgets i
    profile.privateWeight * p.val + profile.scale * q.val +
      profile.linkWeight * (2 * q.val + nineAnchorRemainderCap (p.val + q.val)) ≤
      profile.offset + profile.scale * smallBudgetCross profile p.val q.val := by
  decide +kernel

theorem nine_anchor_small_effective_edge_cap {V : Type*} [DecidableEq V] {I : Finset V}
    (step : Fin 7) (p q s c : V → Nat) {e ord : Nat} (hSize : I.card = 9)
    (hPack : 65 ≤ (∑ a ∈ I, p a) + 2 * (nineAnchorSmallBudgets step).order)
    (hOrd : 2 * (nineAnchorSmallBudgets step).order ≤ ord + ∑ a ∈ I, q a)
    (hLinks : 2 * (nineAnchorSmallBudgets step).order ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a)
    (hBudget : 2 * e + ord + ∑ a ∈ I, c a ≤ 13 * (nineAnchorSmallBudgets step).order)
    (hOccupied : ∀ a ∈ I, p a + q a ≤ 5 ∧ q a ≤ 2 ∧ s a ≤ q a + nineAnchorRemainderCap (p a + q a))
    (hCross : ∀ a ∈ I, nineAnchorConditionedCross (nineAnchorSmallBudgets step).order (p a) (q a) ≤ c a)
    (hTwo : ∀ a ∈ I, p a = 2 → (nineAnchorSmallBudgets step).twoCost ≤ c a)
    (hOne : ∀ a ∈ I, p a = 1 → 0 < q a → (nineAnchorSmallBudgets step).oneUniqueCost ≤ c a)
    (hTwoUniques : ∀ a ∈ I, p a = 2 → q a = 2 → (nineAnchorSmallBudgets step).order - 10 ≤ c a)
    (hOneUniques : ∀ a ∈ I, p a = 1 → q a = 2 → (nineAnchorSmallBudgets step).order - 17 ≤ c a) :
    e ≤ (nineAnchorSmallBudgets step).edgeCap := by
  let profile := nineAnchorSmallBudgets step
  have hPoint (a : V) (ha : a ∈ I) : profile.privateWeight * p a + profile.scale * q a +
      profile.linkWeight * (s a + q a) ≤ profile.offset + profile.scale * c a := by
    obtain ⟨hOcc, hQ, hS⟩ := hOccupied a ha
    have hCost : smallBudgetCross profile (p a) (q a) ≤ c a := by
      apply max_le (hCross a ha)
      apply max_le
      · split
        · rename_i hp
          apply max_le (hTwo a ha hp)
          split
          · rename_i hq
            exact hTwoUniques a ha hp hq
          · exact Nat.zero_le _
        · exact Nat.zero_le _
      · split
        · rename_i h
          apply max_le (hOne a ha h.1 h.2)
          split
          · rename_i hq
            exact hOneUniques a ha h.1 hq
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    have h := small_budget_affine step ⟨p a, by omega⟩ ⟨q a, by omega⟩ hOcc
    change profile.privateWeight * p a + profile.scale * q a +
      profile.linkWeight * (2 * q a + nineAnchorRemainderCap (p a + q a)) ≤
      profile.offset + profile.scale * smallBudgetCross profile (p a) (q a) at h
    have hLink := Nat.mul_le_mul_left profile.linkWeight
      (show s a + q a ≤ 2 * q a + nineAnchorRemainderCap (p a + q a) by omega)
    have hContact := Nat.mul_le_mul_left profile.scale hCost
    omega
  have hEarned := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hEarned
  fin_cases step <;> norm_num [profile, nineAnchorSmallBudgets] at hPack hOrd hLinks hBudget hEarned ⊢ <;> omega

end Erdos151.Order67
