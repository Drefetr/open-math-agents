import Order67PEmptyEightBareSinglesFiveCentres
import Order67PEmptyEightZeroPairLeafRetention

/-! A double-centre leaf terminal retains the other two double-centre leaf pairs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_bare_singles_double_retention
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {a b u p : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b →
    (∀ x ∈ X, x ≠ a → x ≠ b → bareContacts G U x = 2) →
    u ∈ U → p ∈ J ∩ X → Bare G u p → p ≠ a → p ≠ b →
    ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card →
    ∀ w ∈ U, ∀ q ∈ X, q ≠ p → q ≠ a → q ≠ b → Bare G w q → w ∈ J := by
  intro U X hOne hNo ha hb hab hD hu hp hup hpa hpb hk hBudget w hw q hq hqp hqa hqb hwq
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨hpJ,hpX⟩ := mem_inter.mp hp
  rcases hk with h5 | h6
  · obtain ⟨s,_,t,_,hs,_,_,hPair⟩ := zero_pair_k5_bare_singles_centres hUH hCount hOne
      ha hb hab hD hJ ht h5
    have hp' : p ∈ ({s,t} : Finset (Fin 67)) := hPair ▸ hp
    have hpt : p = t := by
      rcases (mem_insert.mp hp') with h | h
      · exact (hs.elim (fun he => hpa (h.trans he)) (fun he => hpb (h.trans he))).elim
      · exact mem_singleton.mp h
    have hqJ : q ∉ J := by
      intro h
      have hq' : q ∈ ({s,t} : Finset (Fin 67)) := hPair ▸ mem_inter.mpr ⟨h,hq⟩
      rcases (mem_insert.mp hq') with hEq | hEq
      · exact hs.elim (fun he => hqa (hEq.trans he)) (fun he => hqb (hEq.trans he))
      · exact hqp ((mem_singleton.mp hEq).trans hpt.symm)
    exact zero_pair_k5_retains_leaves_of_omitted_centers (mem_inter.mpr ⟨hpJ,(mem_sdiff.mp hpX).1⟩)
      hup hOne hNo hu h5 hBudget w hw q hq hqJ hwq
  · exact zero_pair_k6_double_retains_other_leaves hUH hOne hNo hJ hpJ hpX hCount h6
      (hD p hpX hpa hpb) w hw q hq hqp hwq

#print axioms zero_pair_bare_singles_double_retention
end Erdos151.Order67.ThirteenHighThirteen
