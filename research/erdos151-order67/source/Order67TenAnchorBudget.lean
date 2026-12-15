import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Order67TenAnchorProfiles

/-! Derive the numerical profile screen from per-anchor bounds. -/
namespace Erdos151.Order67

open Finset

def tenAnchorGroupCount {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (size : Fin 5) : Nat :=
  (I.filter (fun a => p a = size)).card

private theorem sum_group_weights {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (weight : Fin 5 → Nat) :
    (∑ a ∈ I, weight (p a)) =
      weight 0 * tenAnchorGroupCount I p 0 + weight 1 * tenAnchorGroupCount I p 1 +
      weight 2 * tenAnchorGroupCount I p 2 + weight 3 * tenAnchorGroupCount I p 3 +
      weight 4 * tenAnchorGroupCount I p 4 := by
  rw [← Finset.sum_fiberwise' I p weight]
  simp [tenAnchorGroupCount, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

private theorem mem_le_foldl_max {x : Nat} {values : List Nat} (hx : x ∈ values) (seed : Nat) :
    x ≤ values.foldl max seed := by
  have seed_le (ys : List Nat) (n : Nat) : n ≤ ys.foldl max n := by
    induction ys generalizing n with
    | nil => exact le_rfl
    | cons y ys ih => exact (le_max_left n y).trans (ih _)
  induction values generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right seed x).trans (seed_le ys _)
    · exact ih hx _

private theorem joint_score_bound (joint : Bool) (z : Nat) (p : Fin 5) (q : Nat)
    (hq : q < (tenAnchorConditionedLinks p).length) :
    2 * z + q + (if joint then (tenAnchorConditionedLinks p)[q]?.getD 0 + q else 0) ≤
      tenAnchorConditionedScore joint z p + tenAnchorConditionedCost z p q := by
  let caps := tenAnchorConditionedLinks p
  let cap := caps[q]'hq
  have hCap : caps[q]? = some cap := List.getElem?_eq_getElem hq
  have hMem : (cap, q) ∈ caps.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hCap
  let value := fun (cq : Nat × Nat) => 2 * z + cq.2 + (if joint then cq.1 + cq.2 else 0) -
    tenAnchorConditionedCost z p cq.2
  have hMax : value (cap, q) ≤ (caps.zipIdx.map value).foldl max 0 :=
    mem_le_foldl_max (List.mem_map.mpr ⟨_, hMem, rfl⟩) 0
  change 2 * z + q + (if joint then caps[q]?.getD 0 + q else 0) ≤
    (caps.zipIdx.map value).foldl max 0 + tenAnchorConditionedCost z p q
  simp only [hCap, Option.getD_some]
  exact Nat.sub_le_iff_le_add.mp hMax

private def contactWeight (p : Fin 5) : Nat := (tenAnchorConditionedLinks p).headD 0

private theorem tenAnchor_link_with_unique (p : Fin 5) (q : Nat)
    (hq : q < (tenAnchorConditionedLinks p).length) :
    q + (tenAnchorConditionedLinks p)[q]?.getD 0 ≤ contactWeight p := by
  have hLen : ∀ i : Fin 5, (tenAnchorConditionedLinks i).length ≤ 3 := by decide +kernel
  have h3 := hq.trans_le (hLen p)
  interval_cases q <;> fin_cases p <;> norm_num [tenAnchorConditionedLinks] at hq
  all_goals decide +kernel

/-- The conditioned caps and cross costs give all seven arithmetic profiles
from an ordinary incidence lower bound and the residue degree budget. -/
theorem ten_anchor_profiles_at_most_of_group_budgets {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (q : ι → Nat)
    {z e ordinary cross : Nat} (hz : z ≤ 17) (hI : I.card = 10)
    (hPrivate : (∑ a ∈ I, (p a).val) ≤ 57 - z)
    (hPack : 2 * (57 - z) - (∑ a ∈ I, (p a).val) ≤ 62)
    (hEdges : tenAnchorProfileFloor z ≤ e)
    (hUnique : ∀ a ∈ I, q a < (tenAnchorConditionedLinks (p a)).length)
    (hOrdinary : 2 * z ≤ ordinary + ∑ a ∈ I, q a)
    (hLink : ordinary ≤ ∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0)
    (hCross : (∑ a ∈ I, tenAnchorConditionedCost z (p a) (q a)) ≤ cross)
    (hBudget : 2 * e + ordinary + cross ≤ 13 * z) :
    let c := tenAnchorGroupCount I p
    2 * (57 - z) - (∑ a ∈ I, (p a).val) = 62 ∧ TenAnchorTightProfile z e (c 0) (c 1) (c 2) (c 3) (c 4) := by
  let c := tenAnchorGroupCount I p
  have hCount : c 0 + c 1 + c 2 + c 3 + c 4 = 10 := by
    simpa [c, hI] using (sum_group_weights I p (fun _ => 1)).symm
  have hSizes : (∑ a ∈ I, (p a).val) = tenAnchorPrivateCount (c 1) (c 2) (c 3) (c 4) := by
    simpa [c, tenAnchorPrivateCount] using sum_group_weights I p (fun i => i.val)
  have hContacts : 2 * z ≤ 13 * c 0 + 8 * c 1 + 5 * c 2 + 2 * c 3 := by
    have hCap := sum_le_sum (s := I) (fun a ha => tenAnchor_link_with_unique (p a) (q a) (hUnique a ha))
    rw [sum_add_distrib, sum_group_weights I p contactWeight] at hCap
    change (∑ a ∈ I, q a) + (∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0) ≤
      13 * c 0 + 8 * c 1 + 5 * c 2 + 2 * c 3 + 0 * c 4 at hCap
    omega
  have hScores (joint : Bool) : 20 * z + (∑ a ∈ I, q a) +
      (if joint then (∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0) + (∑ a ∈ I, q a) else 0) ≤
      tenAnchorWeightedScore joint z (c 0) (c 1) (c 2) (c 3) (c 4) + cross := by
    have hEach := sum_le_sum (s := I) (fun a ha => joint_score_bound joint z (p a) (q a) (hUnique a ha))
    cases joint <;> simp only [Bool.false_eq_true, if_false, if_true, sum_add_distrib, sum_const,
      smul_eq_mul, hI] at hEach ⊢ <;>
      rw [sum_group_weights I p (tenAnchorConditionedScore _ z)] at hEach <;>
      simp only [tenAnchorWeightedScore, c] <;> omega
  have hSimple := hScores false
  have hJoint := hScores true
  simp only [Bool.false_eq_true, if_false, if_true, add_zero, c] at hSimple hJoint
  rw [hSizes]
  refine ten_anchor_effective_at_most_sixty_two_profiles hz hCount (hSizes ▸ hPrivate) (hSizes ▸ hPack)
    hEdges hContacts ?_ ?_ <;> dsimp only [c] <;> omega

theorem ten_anchor_profiles_of_group_budgets {ι : Type*} (I : Finset ι) (p : ι → Fin 5) (q : ι → Nat)
    {z e ordinary cross : Nat} (hz : z ≤ 17) (hI : I.card = 10)
    (hPrivate : (∑ a ∈ I, (p a).val) ≤ 57 - z)
    (hPack : 2 * (57 - z) - (∑ a ∈ I, (p a).val) = 62)
    (hEdges : tenAnchorCatalogueFloor z ≤ e)
    (hUnique : ∀ a ∈ I, q a < (tenAnchorConditionedLinks (p a)).length)
    (hOrdinary : 2 * z ≤ ordinary + ∑ a ∈ I, q a)
    (hLink : ordinary ≤ ∑ a ∈ I, (tenAnchorConditionedLinks (p a))[q a]?.getD 0)
    (hCross : (∑ a ∈ I, tenAnchorConditionedCost z (p a) (q a)) ≤ cross)
    (hBudget : 2 * e + ordinary + cross ≤ 13 * z) :
    let c := tenAnchorGroupCount I p
    TenAnchorTightProfile z e (c 0) (c 1) (c 2) (c 3) (c 4) :=
  (ten_anchor_profiles_at_most_of_group_budgets I p q hz hI hPrivate hPack.le
    ((ten_anchor_profile_floor_le_catalogue z).trans hEdges)
    hUnique hOrdinary hLink hCross hBudget).2

end Erdos151.Order67
