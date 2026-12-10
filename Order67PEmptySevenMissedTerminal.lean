import Order67PEmptyConeTerminal
import Order67ThirteenHighThirteenPEmptyBounds

/-! First exact-count package for the `P = empty`, seven eight-spoke case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
/-- At exactly seven eight-spoke highs, the eight-spoke vertices have bare
degree at most nine and at most one high bare contact.  Every other high obeys
the baseline `b + c <= 17` cap. -/
theorem noP_exactly_seven_eight_spoke_grade_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7) :
    (H.filter fun y => spokes G H y = 8).card = 7 ∧
    (∀ u ∈ H.filter fun y => spokes G H y = 8,
      bareDegree G u ≤ 9 ∧ bareContacts G H u ≤ 1) ∧
    (∀ x ∈ H \ (H.filter fun y => spokes G H y = 8),
      bareDegree G x + spokes G H x ≤ 17) := by
  let U := H.filter fun y => spokes G H y = 8
  refine ⟨hCount, ?_, ?_⟩
  · intro u hu
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    exact ⟨noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP huH hu8,
      noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP huH hu8⟩
  · intro x hx
    exact noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_sdiff.mp hx).1

#print axioms noP_exactly_seven_eight_spoke_grade_profile

open Classical in
/-- A missed high at a seven-spoke-class hub has a local successor of order
10--13.  Exact cardinality seven makes it omit at least one member of `U` and
include a high from its six-vertex complement. -/
theorem noP_exactly_seven_missed_high_cone_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hvNot8 : spokes G H v ≠ 8)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ 10 ≤ J.card ∧ J.card ≤ 13 ∧
      (J ∩ H).card + 17 ≤ 2 * J.card ∧
      17 ≤ J.card + bareContacts G (J \ H) u ∧
      (J ∩ U).card ≤ 6 ∧ (J ∩ (H \ U)).Nonempty := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have huU : u ∈ U := mem_filter.mpr ⟨hu, hu8⟩
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv, fun hvU => hvNot8 (mem_filter.mp hvU).2⟩
  obtain ⟨J, hJ, hLocal, hvJ, huJ, hn10, hn13, hWidth, hRetain⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP
      hu hu8 hv hMiss
  have hUle : (J ∩ U).card ≤ 6 := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun hxu => huJ (hxu ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hcard := card_le_card hSub
    rw [card_erase_of_mem huU, hCount] at hcard
    exact hcard
  have hXnonempty : (J ∩ X).Nonempty := by
    refine ⟨v, ?_⟩
    exact mem_inter.mpr ⟨hvJ, hvX⟩
  exact ⟨J, hJ, hLocal, hvJ, huJ, hn10, hn13, hWidth, hRetain, hUle, hXnonempty⟩

#print axioms noP_exactly_seven_missed_high_cone_terminal

end Erdos151.Order67.ThirteenHighThirteen
