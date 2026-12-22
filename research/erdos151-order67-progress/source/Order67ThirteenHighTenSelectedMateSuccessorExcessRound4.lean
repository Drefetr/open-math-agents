import Order67ThirteenHighTenSelectedMateFiveSpokeSwapBudgetRound4
/-! A raw-grade cap of seventy permits at most one excess column besides a retained root. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_raw_seventy_one_other_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    {y : Fin 67} (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70) :
    (∀ p, p ∉ J → p ≠ y → bareContacts G J p ≤ 3) ∧
    (∀ p q, p ∉ J → q ∉ J → p ≠ y → q ≠ y → p ≠ q →
      3 ≤ bareContacts G J p → bareContacts G J q ≤ 2) ∧
    (∀ p, p ∉ J → p ≠ y → 3 ≤ bareContacts G J p →
      (∑ a ∈ J, bareDegree G a) = 70 ∧
      effective G J = 63 ∧ bareContacts G J y = 8 ∧ bareContacts G J p = 3) := by
  let X := univ \ J
  let ex := fun p : Fin 67 => bareContacts G J p - 2
  have hyX : y ∈ X := mem_sdiff.mpr ⟨mem_univ y,hyJ⟩
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ a ∈ J, bareDegree G a) = effective G J + ∑ p ∈ X, ex p at hRaw
  change 63 ≤ effective G J at hFloor
  have hExCap : (∑ p ∈ X, ex p) ≤ 7 := by omega
  change (∑ p ∈ X, (bareContacts G J p - 2)) ≤ 7 at hExCap
  change (∑ a ∈ J, bareDegree G a) = effective G J +
    ∑ p ∈ X, (bareContacts G J p - 2) at hRaw
  have hyEx : 6 ≤ ex y := by dsimp [ex]; omega
  have hPair (p : Fin 67) (hpJ : p ∉ J) (hpy : p ≠ y) :
      ex y + ex p ≤ ∑ q ∈ X, ex q := by
    have hpX : p ∈ X := mem_sdiff.mpr ⟨mem_univ p,hpJ⟩
    have hSub : ({y,p} : Finset (Fin 67)) ⊆ X := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hyX
      · exact hpX
    have hh := sum_le_sum_of_subset_of_nonneg (f := ex) hSub (fun _ _ _ => Nat.zero_le _)
    have hEq : (∑ q ∈ ({y,p} : Finset (Fin 67)), ex q) = ex y + ex p := by rw [sum_pair hpy.symm]
    rw [hEq] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · intro p hpJ hpy
    have hh := hPair p hpJ hpy
    dsimp [ex] at hh hyEx
    omega
  · intro p q hpJ hqJ hpy hqy hpq hp3
    have hpX : p ∈ X := mem_sdiff.mpr ⟨mem_univ p,hpJ⟩
    have hqX : q ∈ X := mem_sdiff.mpr ⟨mem_univ q,hqJ⟩
    have hSub : ({y,p,q} : Finset (Fin 67)) ⊆ X := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hyX
      · exact hpX
      · exact hqX
    have hh := sum_le_sum_of_subset_of_nonneg (f := ex) hSub (fun _ _ _ => Nat.zero_le _)
    have hEq : (∑ r ∈ ({y,p,q} : Finset (Fin 67)), ex r) = ex y + ex p + ex q := by
      rw [sum_insert (by simp [hpy.symm,hqy.symm]),sum_pair hpq]
      omega
    rw [hEq] at hh
    dsimp [ex] at hh hyEx
    omega
  · intro p hpJ hpy hp3
    have hh := hPair p hpJ hpy
    dsimp [ex] at hh hyEx
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega

#print axioms thirteen_ten_raw_seventy_one_other_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
