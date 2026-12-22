import Order67PackingArithmetic

/-! The numerical profiles at effective budget 62 for ten anchors. -/
namespace Erdos151.Order67

/-- Ordinary-link caps by private-group size and ordinary unique count. -/
def tenAnchorConditionedLinks (p : Fin 5) : List Nat :=
  match p.val with
  | 0 => [13, 9, 7]
  | 1 => [8, 6, 4]
  | 2 => [5, 3, 2]
  | 3 => [2, 1]
  | _ => [0]

/-- Lower bound on edges from one private group to the residue. -/
def tenAnchorConditionedCost (z : Nat) (p : Fin 5) (q : Nat) : Nat :=
  match p.val with
  | 0 => 0
  | 1 => if q = 0 then 0 else z - 12
  | 2 => z - (if q = 0 then 8 else if q = 1 then 6 else 5)
  | 3 => z - (if q = 0 then 3 else 2)
  | _ => max z (2 * z - 8)

/-- The shift of twice the residue order keeps the scores natural.
The joint score also adds the permitted ordinary-link incidences and
the unique-contact credit from the ordinary incidence bound. -/
def tenAnchorConditionedScore (joint : Bool) (z : Nat) (p : Fin 5) : Nat :=
  ((tenAnchorConditionedLinks p).zipIdx.map fun (cap, q) =>
    2 * z + q + (if joint then cap + q else 0) - tenAnchorConditionedCost z p q).foldl max 0

def tenAnchorWeightedScore (joint : Bool) (z c0 c1 c2 c3 c4 : Nat) : Nat :=
  tenAnchorConditionedScore joint z 0 * c0 + tenAnchorConditionedScore joint z 1 * c1 +
    tenAnchorConditionedScore joint z 2 * c2 + tenAnchorConditionedScore joint z 3 * c3 +
    tenAnchorConditionedScore joint z 4 * c4

/-- The density inputs used in the effective-62 profile argument. -/
def tenAnchorCatalogueFloor : Nat → Nat
  | 10 => 14
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 41
  | 15 => 50
  | z => tenAnchorResidualEdgeFloor z

/-- The profile exclusion only needs 39 and 47 edges at orders 14 and 15. -/
def tenAnchorProfileFloor : Nat → Nat
  | 14 => 39
  | 15 => 47
  | z => tenAnchorCatalogueFloor z

theorem ten_anchor_profile_floor_le_catalogue (z : Nat) : tenAnchorProfileFloor z ≤ tenAnchorCatalogueFloor z := by
  unfold tenAnchorProfileFloor
  split <;> first | decide | exact le_rfl

/-- The seven profiles that pass the conditioned link and cross-edge budgets. -/
def TenAnchorTightProfile (z e c0 c1 c2 c3 c4 : Nat) : Prop :=
  (z = 9 ∧ e = 9 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 8) ∨
  (z = 10 ∧ (e = 14 ∨ e = 15) ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 4 ∧ c3 = 0 ∧ c4 = 6) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 3 ∧ c3 = 4 ∧ c4 = 3) ∨
  (z = 11 ∧ e = 19 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 6 ∧ c4 = 2) ∨
  (z = 12 ∧ e = 26 ∧ c0 = 0 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 9 ∧ c4 = 0) ∨
  (z = 12 ∧ e = 26 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 2 ∧ c3 = 8 ∧ c4 = 0)

set_option maxHeartbeats 1200000 in
/-- The weighted sum of the two budget inequalities retains the dependence
between the ordinary-link cap and the cost of each possible unique count. -/
theorem ten_anchor_effective_at_most_sixty_two_profiles {z e c0 c1 c2 c3 c4 : Nat}
    (hz : z ≤ 17) (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hpack : 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 ≤ 62)
    (hedges : tenAnchorProfileFloor z ≤ e)
    (hcontacts : 2 * z ≤ 13 * c0 + 8 * c1 + 5 * c2 + 2 * c3)
    (hcost : 2 * e + 9 * z ≤ tenAnchorWeightedScore false z c0 c1 c2 c3 c4)
    (hjoint : 2 * e + 11 * z ≤ tenAnchorWeightedScore true z c0 c1 c2 c3 c4) :
    2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 = 62 ∧
      TenAnchorTightProfile z e c0 c1 c2 c3 c4 := by
  have hlinear : 2 * (57 - z) ≤ 62 + tenAnchorPrivateCount c1 c2 c3 c4 := by omega
  clear hpack
  interval_cases z <;>
    norm_num [tenAnchorWeightedScore, tenAnchorConditionedScore, tenAnchorConditionedLinks,
      tenAnchorConditionedCost, List.zipIdx, tenAnchorProfileFloor, tenAnchorCatalogueFloor,
      tenAnchorResidualEdgeFloor, tenAnchorPrivateCount, TenAnchorTightProfile, Nat.max_def] at * <;>
    try omega
  all_goals
    have h4 : c4 ≤ 10 := by omega
    interval_cases c4 <;> omega

theorem ten_anchor_effective_sixty_two_profiles {z e c0 c1 c2 c3 c4 : Nat}
    (hz : z ≤ 17) (hgroups : c0 + c1 + c2 + c3 + c4 = 10)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 c4 ≤ 57 - z)
    (hpack : 2 * (57 - z) - tenAnchorPrivateCount c1 c2 c3 c4 = 62)
    (hedges : tenAnchorCatalogueFloor z ≤ e)
    (hcontacts : 2 * z ≤ 13 * c0 + 8 * c1 + 5 * c2 + 2 * c3)
    (hcost : 2 * e + 9 * z ≤ tenAnchorWeightedScore false z c0 c1 c2 c3 c4)
    (hjoint : 2 * e + 11 * z ≤ tenAnchorWeightedScore true z c0 c1 c2 c3 c4) :
    TenAnchorTightProfile z e c0 c1 c2 c3 c4 :=
  (ten_anchor_effective_at_most_sixty_two_profiles hz hgroups hprivate hpack.le
    ((ten_anchor_profile_floor_le_catalogue z).trans hedges) hcontacts hcost hjoint).2

end Erdos151.Order67
