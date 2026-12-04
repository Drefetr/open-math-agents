import Order67ElevenAnchorTwoUniqueCost
import Order67ElevenAnchorUniqueCaps

/-! Physical cross-cost and ordinary-unique credit for an eleven-anchor group. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenAnchorCrossBase (z p : Nat) : Nat :=
  if p = 2 then z - 3 else if p = 3 then max z (2 * z - 6) else 0

def elevenAnchorUniqueCredit (z p : Nat) : Nat :=
  if p = 0 then 2 else if p = 1 then min 2 (7 - z)
  else if p = 2 then if z ≤ 2 then 1 else 0 else 0

open Classical in
/-- The scanner's per-group ordinary-unique credit is a consequence of the
physical cross costs and unique-fiber bounds. -/
theorem eleven_anchor_actual_joint_credit {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I R a).card
    elevenAnchorCrossBase R.card p + q ≤ crossContacts (G := G) I R a + elevenAnchorUniqueCredit R.card p := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let U := ordinaryUnique (G := G) I R a
  let p := P.card
  let q := U.card
  let cross := crossContacts (G := G) I R a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three hNo14 hI hSize ha
  have hq : q ≤ 2 := eleven_anchor_unique_le_two hG hLocal ha
  have hsum := (eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha).1
  change p + q ≤ 3 at hsum
  change elevenAnchorCrossBase R.card p + q ≤ cross + elevenAnchorUniqueCredit R.card p
  interval_cases hp' : p
  · simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
    omega
  · by_cases hq2 : q = 2
    · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < U.card by omega)
      have hc := eleven_anchor_size_one_two_uniques_cross_cost hG hNo14 hI hLocal hSize ha
        (show P.card = 1 from hp') hx hy hxy
      change R.card - 5 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
      omega
    · by_cases hq0 : q = 0
      · simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp', hq0]
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
        have hc := eleven_anchor_size_one_unique_cross_cost hG hNo14 hI hSize ha
          (show P.card = 1 from hp') hx
        change R.card - 6 ≤ cross at hc
        simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
        omega
  · by_cases hq0 : q = 0
    · have hc := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha (show P.card = 2 from hp')
      change R.card - 3 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp', hq0]
      omega
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
      have hc := eleven_anchor_size_two_unique_cross_cost hNo14 hI hSize ha (show P.card = 2 from hp') hx
      change R.card - 2 ≤ cross at hc
      simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
      split <;> omega
  · have hc := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha (show P.card = 3 from hp')
    change max R.card (2 * R.card - 6) ≤ cross at hc
    simp [elevenAnchorCrossBase, elevenAnchorUniqueCredit, hp']
    omega

end Erdos151.Order67
