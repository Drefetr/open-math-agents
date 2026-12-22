import Order67ThirteenHighTwelveNoEightNineANoTwoExteriorSeven

/-! At nine A, two non-P exterior highs have at most six spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_a_two_deficient_exterior
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ∃ x y : Fin 67, x ≠ y ∧ x ∈ H ∧ y ∈ H ∧ x ≠ p ∧ y ≠ p ∧
      ¬ (bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      ¬ (bareDegree G y = 9 ∧ spokes G H y = 7) ∧
      spokes G H x ≤ 6 ∧ spokes G H y ≤ 6 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let O := H \ A
  let R := O.erase p
  have hpA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hpH,hpA⟩
  have hA9' : A.card = 9 := hA9
  have hO4 : O.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hH, hA9']
  have hR3 : R.card = 3 := by rw [card_erase_of_mem hpO, hO4]
  have hRinfo (z : Fin 67) (hz : z ∈ R) : z ∈ H ∧ z ≠ p ∧
      ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) := by
    have he := mem_erase.mp hz
    have ho := mem_sdiff.mp he.2
    exact ⟨ho.1, he.1, fun ht => ho.2 (mem_filter.mpr ⟨ho.1, ht⟩)⟩
  have hAtMost : (R.filter (fun z => spokes G H z = 7)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxR := (mem_filter.mp hx).1
    have hyR := (mem_filter.mp hy).1
    have hxI := hRinfo x hxR
    have hyI := hRinfo y hyR
    exact rank_twelve_no_eight_nine_a_no_two_exterior_seven_spokes c hH hAlpha hSpokes hA9
      hpH hp10 hxI.1 hxI.2.2 (mem_filter.mp hx).2 hyI.1 hyI.2.2 (mem_filter.mp hy).2 (Ne.symm hxy)
  let D := R.filter (fun z => spokes G H z ≠ 7)
  have hPartition := card_filter_add_card_filter_not (s := R) (fun z => spokes G H z = 7)
  change (R.filter (fun z => spokes G H z = 7)).card + D.card = R.card at hPartition
  have hD2 : 2 ≤ D.card := by omega
  obtain ⟨x, hxD⟩ := card_pos.mp (by omega : 0 < D.card)
  have hErase : 0 < (D.erase x).card := by rw [card_erase_of_mem hxD]; omega
  obtain ⟨y, hyE⟩ := card_pos.mp hErase
  have hyD := (mem_erase.mp hyE).2
  have hyx := (mem_erase.mp hyE).1
  have hxI := hRinfo x (mem_filter.mp hxD).1
  have hyI := hRinfo y (mem_filter.mp hyD).1
  have hxCap := hSpokes x hxI.1
  have hyCap := hSpokes y hyI.1
  refine ⟨x,y,hyx.symm,hxI.1,hyI.1,hxI.2.1,hyI.2.1,hxI.2.2,hyI.2.2,?_,?_⟩
  . have := (mem_filter.mp hxD).2; omega
  . have := (mem_filter.mp hyD).2; omega

#print axioms rank_twelve_no_eight_nine_a_two_deficient_exterior
end Erdos151.Order67
