import Order67ElevenAnchorJointCredit
import Order67ElevenAnchorSixCost

/-! Include the six-vertex matching obstruction in the joint-credit bound. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenAnchorRefinedCrossBase (z e p : Nat) : Nat :=
  if z = 6 ∧ e = 6 ∧ p = 3 then 7 else elevenAnchorCrossBase z p

open Classical in
theorem eleven_anchor_actual_refined_joint_credit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I R a).card
    elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card p + q ≤
      crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p := by
  let R := residue (G := G) I
  let p := (privateGroup (G := G) I a).card
  let q := (ordinaryUnique (G := G) I R a).card
  change elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card p + q ≤
    crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p
  by_cases h : R.card = 6 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card = 6 ∧ p = 3
  · obtain ⟨hR, hE, hp⟩ := h
    have hq := (eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha).2.2.2 hp
    change q = 0 at hq
    have hc := eleven_anchor_six_saturated_cross_cost hG hNo14 hI hSize ha hR hE hp
    simpa [elevenAnchorRefinedCrossBase, elevenAnchorUniqueCredit, hR, hE, hp, hq] using hc
  · have hc := eleven_anchor_actual_joint_credit hG hNo14 hI hLocal hSize ha
    change elevenAnchorCrossBase R.card p + q ≤ crossContacts (G := G) I R a +
      elevenAnchorUniqueCredit R.card p at hc
    simpa [elevenAnchorRefinedCrossBase, h] using hc

open Classical in
/-- Each physical private group pays its refined baseline cross cost. -/
theorem eleven_anchor_actual_refined_base {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    elevenAnchorRefinedCrossBase R.card (G.induce (R : Set (Fin 67))).edgeFinset.card
      (privateGroup (G := G) I a).card ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let p := (privateGroup (G := G) I a).card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change elevenAnchorRefinedCrossBase R.card e p ≤ crossContacts (G := G) I R a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  interval_cases hp' : p
  · simp [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase]
  · simp [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase]
  · have hc := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha (show p = 2 from hp')
    simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase] using hc
  · by_cases h : R.card = 6 ∧ e = 6
    · have hc := eleven_anchor_six_saturated_cross_cost hG hNo14 hI hSize ha h.1 h.2 (show p = 3 from hp')
      simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, h.1, h.2] using hc
    · have hc := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha (show p = 3 from hp')
      simpa [elevenAnchorRefinedCrossBase, elevenAnchorCrossBase, h] using hc

end Erdos151.Order67
