import InactiveLoad
import Schedule

/-!
Price the inactive load of a prefix of the actual deleted set. The pool
can be the whole root live set, the prescribed final deletions, or any
superset of them. Only the supply is restricted to this pool. Demand
still comes from all initially high rows.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private weighted_survivors weighted_lost from WeightedTouch
open private trigger_high from Schedule
noncomputable section

variable {n C j : ℕ} {G : SimpleGraph (Fin n)} {A P D pool : Finset (Fin n)}
  {U σ r d b : ℤ} {f : ℕ → ℤ}

/-- Reserve at least the sum of the cheapest j-i inactive loads at the
optimal offset h. Every offset gives an upper bound on prefix spending. -/
def prefixBudget (G : SimpleGraph (Fin n)) (pool : Finset (Fin n)) (U : ℤ) (j i : ℕ)
    (h : ℤ) : ℤ :=
  U - h * ((j:ℤ)-i) + ∑ y ∈ pool, max 0 (h - inactiveAt G y)

theorem prefix_budget_bound (inc : A ⊆ D) (poolD : D ⊆ pool) (cardD : D.card = j)
    (total : (∑ x ∈ D, inactiveAt G x) ≤ U) (h : ℤ) :
    (∑ x ∈ A, inactiveAt G x) ≤ prefixBudget G pool U j A.card h := by
  have loss : (∑ y ∈ D \ A, (h - inactiveAt G y)) ≤ ∑ y ∈ pool, max 0 (h - inactiveAt G y) := by
    refine le_trans (sum_le_sum fun y _ => le_max_right 0 (h - inactiveAt G y)) ?_
    exact sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans poolD) fun _ _ _ => le_max_left ..
  have size : ((D \ A).card:ℤ) = (j:ℤ) - A.card := by
    have := card_sdiff_add_card_eq_card inc
    omega
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, size, mul_comm _ h] at loss
  have := sum_sdiff (f := inactiveAt G) inc
  unfold prefixBudget
  omega

/-- Supply from erasing one row, with the baseline energy loss of eight
moved to the supply side. -/
def touchSupply (C : ℕ) (G : SimpleGraph (Fin n)) (r : ℤ) (y : Fin n) : ℤ :=
  8 + into (bare G) (liveSet G univ) y + weight C G r y - extraAt G univ y

/-- Keep the sum over the actual prefix before taking any prices. -/
theorem weighted_touch_prefix (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (erased : univ \ P ⊆ liveSet G univ)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) :
    (∑ y ∈ highRows C G r, weight C G r y) ≤
      energy G univ - energy G P - 8*((univ \ P).card:ℤ) +
        ∑ y ∈ univ \ P, touchSupply C G r y := by
  have cnt := sum_sdiff (f := weight C G r) (liveSet_subset (G := G) (subset_univ P))
  have part : (∑ y ∈ highRows C G r, weight C G r y) ≤ ∑ y ∈ liveSet G univ, weight C G r y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun _ _ _ => le_min (le_max_left ..) (le_max_left ..)
  have := weighted_survivors low
  have := weighted_lost h4 cap r erased
  unfold touchSupply
  rw [energy_drop (subset_univ P), sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, nsmul_eq_mul]
  omega

/-- Each deleted row can be used in the prefix or the suffix, never
both. The price z is the scaled premium for a prefix slot. -/
def budgetRow (C : ℕ) (G : SimpleGraph (Fin n)) (r d b z h : ℤ) (y : Fin n) : ℤ :=
  max 0 (h - b*inactiveAt G y +
    if y ∈ highRows C G r then max 0 (d*touchSupply C G r y - z) else 0)

/-- Integer scaling d prices one unit of inactive load at b/d. The signed
offset h prices inclusion among the j deletions. Optimising h takes the top
j adjusted rows, retaining negative entries when necessary. -/
def budgetPrice (C : ℕ) (G : SimpleGraph (Fin n)) (pool : Finset (Fin n)) (U : ℤ)
    (j i : ℕ) (r d b z h : ℤ) : ℤ :=
  d * (∑ y ∈ highRows C G r, weight C G r y) -
    (b * U - h*j + z*i + ∑ y ∈ pool, budgetRow C G r d b z h y)

/-- Jointly price the prefix A and its disjoint complement in D.
Only members of A have to be high. All of D counts against the budget. -/
theorem budget_supply_bound (erased : A ⊆ highRows C G r)
    (inc : A ⊆ D) (poolD : D ⊆ pool) (cardD : D.card = j)
    (total : (∑ x ∈ D, inactiveAt G x) ≤ U) (d : ℤ) (hb : 0 ≤ b) (z h : ℤ) :
    d * (∑ y ∈ A, touchSupply C G r y) ≤
      b * U - h*j + z*A.card + ∑ y ∈ pool, budgetRow C G r d b z h y := by
  have charge :
      (∑ y ∈ D, (h - b*inactiveAt G y + if y ∈ A then d*touchSupply C G r y - z else 0)) ≤
        ∑ y ∈ pool, budgetRow C G r d b z h y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg poolD
      (fun y _ _ => show 0 ≤ budgetRow C G r d b z h y from le_max_left ..))
    apply sum_le_sum
    intro y _
    apply le_trans _ (le_max_right ..)
    apply add_le_add le_rfl
    by_cases hy : y ∈ A
    · rw [if_pos hy, if_pos (erased hy)]
      exact le_max_right ..
    · rw [if_neg hy]
      split
      · exact le_max_left ..
      · exact le_rfl
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, cardD,
    sum_ite_mem, inter_eq_right.mpr inc, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, mul_comm _ h, mul_comm _ z] at charge
  have := mul_le_mul_of_nonneg_left total hb
  omega

/-- Necessary inequality if the live maximum has already dropped below r. -/
theorem budget_touch_bound (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (erased : univ \ P ⊆ highRows C G r)
    (inc : univ \ P ⊆ D) (poolD : D ⊆ pool) (cardD : D.card = j)
    (total : (∑ x ∈ D, inactiveAt G x) ≤ U)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y)
    (hd : 0 < d) (hb : 0 ≤ b) (z h : ℤ) :
    budgetPrice C G pool U j (univ \ P).card r d b z h ≤
      d * (energy G univ - energy G P - 8*((univ \ P).card:ℤ)) := by
  have touch := mul_le_mul_of_nonneg_left
    (weighted_touch_prefix h4 cap (erased.trans (filter_subset ..)) low) hd.le
  have := budget_supply_bound erased inc poolD cardD total d hb z h
  rw [mul_add] at touch
  unfold budgetPrice
  omega

/-- Time-dependent threshold incorporating terminal inactive degrees. -/
def BudgetTrigger (C : ℕ) (G : SimpleGraph (Fin n)) (pool : Finset (Fin n)) (U : ℤ)
    (j : ℕ) (σ : ℤ) (f : ℕ → ℤ) (i : ℕ) (r : ℤ) : Prop :=
  r ≤ -2*((C:ℤ)-8) ∨
  (i = 0 ∧ (highRows C G r).Nonempty) ∨
  ∃ d b z h : ℤ, 0 < d ∧ 0 ≤ b ∧ d * (σ - f i) < budgetPrice C G pool U j i r d b z h

theorem BudgetTrigger.high {x : Fin n}
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
    (erased : univ \ P ⊆ highRows C G r)
    (inc : univ \ P ⊆ D) (poolD : D ⊆ pool) (cardD : D.card = j)
    (total : (∑ x ∈ D, inactiveAt G x) ≤ U)
    (test : BudgetTrigger C G pool U j σ f (univ \ P).card r)
    (upper : energy G univ - energy G P ≤ σ - f (univ \ P).card + 8*((univ \ P).card:ℤ)) :
    adaptiveScore C G P x ≤ -r := by
  rcases test with trivialBound | start | ⟨d,b,z,h,hd,hb,strict⟩
  · exact trigger_high h4 cap hx least erased (Or.inl trivialBound) upper
  · exact trigger_high h4 cap hx least erased (Or.inr (Or.inl start)) upper
  by_contra! missed
  have low (y) (hy : y ∈ liveSet G P) := lt_of_lt_of_le missed (least y hy)
  have est := budget_touch_bound h4 cap erased inc poolD cardD total low hd hb z h
  exact (not_le_of_gt strict) (est.trans (mul_le_mul_of_nonneg_left (by omega) hd.le))

#print axioms prefix_budget_bound
#print axioms weighted_touch_prefix
#print axioms budget_supply_bound
#print axioms budget_touch_bound
#print axioms BudgetTrigger.high

end
end Erdos151.Adaptive
