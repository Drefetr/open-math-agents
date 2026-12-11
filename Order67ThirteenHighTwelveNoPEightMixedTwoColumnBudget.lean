import Order67ThirteenHighTwelveNoPEightMixedSixRawCap

/-! Two specified omitted columns consume the same allowance as the selected center's deficiency. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem two_column_deficiency_bound {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p a b : Fin 67}
    (K : EightMixedProbe G H u p) (hpH : p ∈ H)
    (ha : a ∈ (H \ K.anchors).erase u) (hb : b ∈ (H \ K.anchors).erase u) (hab : a ≠ b) :
    let U := H.filter fun x => spokes G H x = 8
    let q (x : Fin 67) := 2 - bareContacts G (K.anchors ∩ H) x - (if x ∈ U then 1 else 0)
    (7 - spokes G H p) + q a + q b ≤ 2 := by
  intro U q
  let S := K.anchors ∩ H
  let O := (H \ K.anchors).erase u
  have hAB : ({a,b} : Finset (Fin 67)) ⊆ O := insert_subset ha (singleton_subset_iff.mpr hb)
  have hShort := sum_le_sum_of_subset_of_nonneg (f := q) hAB (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (fun h => hab (mem_singleton.mp h)),sum_singleton] at hShort
  have hDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  have h := K.budget
  dsimp only at h
  change 10 + (∑ x ∈ S, (7 - spokes G H x)) + _ + (∑ y ∈ O, q y) ≤ 2 * (K.anchors ∩ U).card at h
  have hK : (K.anchors ∩ U).card ≤ 6 := K.count_upper
  omega

#print axioms two_column_deficiency_bound
end Erdos151.Order67.EightMixedProbe
