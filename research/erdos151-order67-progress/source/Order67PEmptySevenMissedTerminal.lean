import Order67PEmptyConeTerminal
import Order67ThirteenHighThirteenPEmptyBounds
import Order67ElevenHighThirteenAfterNine

/-! First exact-count package for the `P = empty`, seven eight-spoke case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
/-- A degree-twelve high in the exactly-seven case must have a bare neighbor
among the seven eight-spoke highs: its bare row has at least seven high
neighbors, while the complementary high class has only six vertices. -/
theorem noP_grade_twelve_bare_row_meets_U_of_exactly_seven_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 12) :
    (bareRow G u ∩ (H.filter fun y => spokes G H y = 8)).Nonempty := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hc : spokes G H u ≤ 5 := by
    have h := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    omega
  have hAH : (A ∩ H).card + spokes G H u = 12 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hXcard : (H \ U).card = 6 := by
    rw [card_sdiff_of_subset (filter_subset _ _), hH, hCount]
  by_contra hEmpty
  have hAU : A ∩ U = ∅ := not_nonempty_iff_eq_empty.mp hEmpty
  have hSub : A ∩ H ⊆ H \ U := by
    intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, ?_⟩
    intro hxU
    have hxAU : x ∈ A ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1, hxU⟩
    simp [hAU] at hxAU
  have hLe := card_le_card hSub
  have hLowRow : 7 ≤ (A ∩ H).card := by omega
  omega

#print axioms noP_grade_twelve_bare_row_meets_U_of_exactly_seven_eight_spoke_highs

open Classical in
/-- A degree-twelve high in the exactly-seven case produces a retained-hub
cone terminal: one of its bare high neighbors is in U, and the enlargement
chain from that neighbor's eight low spokes contains the degree-twelve hub. -/
theorem noP_grade_twelve_exactly_seven_cone_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 12) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ v ∈ U, Bare G u v ∧
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
        u ∈ J ∧ v ∉ J ∧ 10 ≤ J.card ∧ J.card ≤ 13 ∧
        (J ∩ H).card + 17 ≤ 2 * J.card ∧
        17 ≤ J.card + bareContacts G (J \ H) v ∧
        (J ∩ U).card ≤ 6 ∧ (J ∩ X).Nonempty := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  obtain ⟨v, hv⟩ :=
    noP_grade_twelve_bare_row_meets_U_of_exactly_seven_eight_spoke_highs
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hb
  obtain ⟨hvA, hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH, hv8⟩ := mem_filter.mp hvU
  have huv : Bare G u v := (mem_filter.mp hvA).2
  have huC : spokes G H u ≤ 5 := by
    have h := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    omega
  have huU : u ∉ U := by
    intro huU
    have hu8 := (mem_filter.mp huU).2
    omega
  have hvu : Bare G v u :=
    ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
  obtain ⟨J, hJ, hLocal, huJ, hvJ, hn10, hn13, hWidth, hRetain⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP
      hvH hv8 hu huv.1.symm
  have hUle : (J ∩ U).card ≤ 6 := by
    have hSub : J ∩ U ⊆ U.erase v := by
      intro x hx
      exact mem_erase.mpr ⟨fun hxv => hvJ (hxv ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hcard := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hvH, hv8⟩), hCount] at hcard
    exact hcard
  have hXnonempty : (J ∩ X).Nonempty := by
    refine ⟨u, mem_inter.mpr ⟨huJ, mem_sdiff.mpr ⟨hu, huU⟩⟩⟩
  exact ⟨v, hvU, huv, J, hJ, hLocal, huJ, hvJ, hn10, hn13,
    hWidth, hRetain, hUle, hXnonempty⟩

#print axioms noP_grade_twelve_exactly_seven_cone_terminal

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
