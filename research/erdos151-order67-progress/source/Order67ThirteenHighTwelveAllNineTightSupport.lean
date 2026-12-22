import Order67ThirteenHighTwelveSevenAExteriorPressure

/-! The omitted high graph at a saturated six-high support. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem all_nine_tight_support_omitted_high_degree
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hH : H.card = 13) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hSH : S ⊆ H) (hI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hDef : (∑ v ∈ S, (7 - spokes G H v)) = 2)
    (hCols : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :
    ∀ v ∈ H \ S, bareContacts G S v = 2 ∧
      bareContacts G (H \ S) v = 7 - spokes G H v := by
  let O := H \ S
  have hO7 : O.card = 7 := by
    change (H \ S).card = 7
    rw [card_sdiff_of_subset hSH,hH,hS6]
  have hDeg (v : Fin 67) (hv : v ∈ H) :
      bareContacts G H v = 2 + (7 - spokes G H v) := by
    have h := all_nine_bare_degree_cut hB hv
    have hs := hSp v hv
    omega
  have hOut : (∑ v ∈ O, bareContacts G S v) = 14 := by
    rw [show (∑ v ∈ O, bareContacts G S v) = ∑ v ∈ S, bareContacts G H v
      from sum_outside_contacts (H := H) hI,
      sum_congr rfl (fun v hv => hDeg v (hSH hv)),
      sum_add_distrib,sum_const,smul_eq_mul,hS6,hDef]
  intro v hv
  have hCard : (O.erase v).card = 6 := by rw [card_erase_of_mem hv,hO7]
  have hh := sum_le_sum (s := O.erase v) (fun x hx => hCols x (mem_erase.mp hx).2)
  rw [sum_const,smul_eq_mul,hCard] at hh
  have hSplit := sum_erase_add O (fun x => bareContacts G S x) hv
  have hc := hCols v hv
  have he : bareContacts G S v = 2 := by omega
  have hp := bareContacts_partition (G := G) (I := H) (H := S) v
  rw [inter_eq_right.mpr hSH,he] at hp
  exact ⟨he,by have := hDeg v (mem_sdiff.mp hv).1; omega⟩

#print axioms all_nine_tight_support_omitted_high_degree
end Erdos151.Order67.RankTwelveCrossing
