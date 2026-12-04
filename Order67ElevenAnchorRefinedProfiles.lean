import Order67ElevenAnchorProfilesPhysical
import Order67ElevenAnchorRefinedCredit

/-! Include the six-vertex matching obstruction in the actual profile budget. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenAnchorRefinedSaturatedCost (z e : Nat) : Nat :=
  if z = 6 ∧ e = 6 then 7 else max z (2 * z - 6)

open Classical in
theorem eleven_anchor_actual_refined_numeric_budgets {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let priv := c 1 + 2 * c 2 + 3 * c 3
    z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
      (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
      2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + z ≤
        12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2 := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let priv := c 1 + 2 * c 2 + 3 * c 3
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := fun a => crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change z ≤ 8 ∧ c 0 + c 1 + c 2 + c 3 = 11 ∧ priv ≤ 56 - z ∧
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + priv = 2 * (56 - z) ∧
    2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + z ≤
      12 * z + 2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2
  obtain ⟨hz,hcounts,hpriv,hidentity,_⟩ := eleven_anchor_actual_numeric_budgets hG hNo14 hI hLocal hSize
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  change z ≤ ord ∧ 2 * z ≤ ord + ∑ a ∈ I, q a ∧
    2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z at hPhys
  have hJoint := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_refined_joint_credit hG hNo14 hI hLocal hSize ha)
  change (∑ a ∈ I, (elevenAnchorRefinedCrossBase z e (privateGroup (G := G) I a).card + q a)) ≤
    ∑ a ∈ I, (cross a + elevenAnchorUniqueCredit z (privateGroup (G := G) I a).card) at hJoint
  simp only [sum_add_distrib] at hJoint
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorRefinedCrossBase z e),
    eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorUniqueCredit z)] at hJoint
  norm_num only [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, elevenAnchorUniqueCredit] at hJoint
  simp only [and_false, and_true, false_and, true_and, if_true, if_false,
    zero_mul, zero_add, add_zero] at hJoint
  change (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 + (∑ a ∈ I, q a) ≤
    (∑ a ∈ I, cross a) + (2 * c 0 + min 2 (7 - z) * c 1 + (if z ≤ 2 then 1 else 0) * c 2) at hJoint
  exact ⟨hz,hcounts,hpriv,hidentity,by omega⟩

open Classical in
/-- The ordinary-contact minimum also supplies the scanner's separate
baseline ceiling, including the special six-edge residue. -/
theorem eleven_anchor_actual_refined_baseline_budget {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    let z := R.card
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ 12 * z := by
  let R := residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  let z := R.card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let cross := fun a => crossContacts (G := G) I R a
  change 2 * e + (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ 12 * z
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  have hOrd : z ≤ ord := hPhys.1
  have hBudget : 2 * e + ord + ∑ a ∈ I, cross a ≤ 13 * z := hPhys.2.2
  have hCosts := sum_le_sum (s := I) (fun a ha => eleven_anchor_actual_refined_base hG hNo14 hI hSize ha)
  change (∑ a ∈ I, elevenAnchorRefinedCrossBase z e (privateGroup (G := G) I a).card) ≤
    ∑ a ∈ I, cross a at hCosts
  rw [eleven_anchor_sum_private_weights hNo14 hI hSize (elevenAnchorRefinedCrossBase z e)] at hCosts
  norm_num only [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase] at hCosts
  simp only [and_false, and_true, false_and, true_and, if_true, if_false,
    zero_mul, zero_add, add_zero] at hCosts
  change (z - 3) * c 2 + elevenAnchorRefinedSaturatedCost z e * c 3 ≤ ∑ a ∈ I, cross a at hCosts
  omega

end Erdos151.Order67
