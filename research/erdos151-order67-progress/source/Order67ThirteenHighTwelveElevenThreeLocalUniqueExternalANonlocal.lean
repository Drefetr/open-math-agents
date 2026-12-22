import Order67ThirteenHighTwelveElevenThreeLocalUniqueTripleProfile
import Order67ThirteenHighTwelveElevenThreeLocalUniqueTripleAOld

/-! External seven-spoke grade-nine bare rows are nonlocal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_nine_seven_nonlocal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hw : w ∈ (H \ bareRow G u).erase u)
    (hw9 : bareDegree G w = 9) (hw7 : spokes G H w = 7) : ¬ OrdinaryLocal G (bareRow G w) := by
  let C := bareRow G w
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC9 : C.card = 9 := (bare_row_card w).trans hw9
  have hwC : w ∉ C := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hWidth : (C ∩ H).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hAll : bareContacts G C w = 9 := by
    change (C.filter (Bare G w)).card = 9
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC9]
  intro hLocal
  have hFloor : 52 ≤ effective G C := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := C) (r := 10) (by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hwx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hwB (mem_filter.mpr ⟨ mem_univ _, ⟨ hwx.1.symm, fun ⟨ z, huz, hwz ⟩ => hwx.2 ⟨ z, hwz, huz ⟩ ⟩ ⟩)
    exact hUnique x hxH hxu)
  have hCards := card_sdiff_add_card_inter C H
  have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwC ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_nine_seven_nonlocal
end Erdos151.Order67
