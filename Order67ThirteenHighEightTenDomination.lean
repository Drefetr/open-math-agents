import Order67ThirteenHighThirteenPQ
import Order67TwelveHighUpperRefinedBudget
import Order67NormalForm

/-! Direct domination and purity for highs of bare degree ten with eight low spokes. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective step_high_bound)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem no_eleven_retaining_seven_low_eight_total
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {J : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 3) (hRetain : 7 ≤ bareContacts G (J \ H) u)
    (hTotal : 8 ≤ bareContacts G J u) : False := by
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have centerBound {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (huI : u ∉ I) :
      effective G I + (bareContacts G I u - 2) ≤ ∑ v ∈ I, bareDegree G v := by
    simpa using effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hI huI
  by_cases hLocal : OrdinaryLocal G J
  · have hFloor := effective_floor_at_local_eleven hG hNo14 hJ hLocal hJ11
    change 74 ≤ effective G J at hFloor
    have hRaw := centerBound hJ huJ
    have hCap := independent_bare_sum_high_low_cap hLow (I := J) (r := 13)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha)
    have hPart := card_sdiff_add_card_inter J H
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hLocal
  have hK12 : K.card = 12 := by have := hStep.size; omega
  have hKWidth := step_high_bound (H := H) hStep
  have hKKeep := low_contacts_drop_at_most_one (H := H) u hStep
  have hKeep : 6 ≤ bareContacts G (K \ H) u := by omega
  have hDrop : bareContacts G J u - 1 ≤ bareContacts G K u := by
    simpa using low_contacts_drop_at_most_one (H := (∅ : Finset (Fin 67))) u hStep
  obtain ⟨hKLocal, hBudget⟩ := twelve_local_and_budget_of_width_six_retaining_six
    hG hNo14 hH hLow hSpokes hu hK hK12 (by omega) (by omega)
  have huK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) u)
  have hFloor := effective_floor_at_local_twelve hG hNo14 hK hKLocal hK12
  change 84 ≤ effective G K at hFloor
  have hRaw := centerBound hK huK
  have hCap := raw_deficit_budget_thirteen hG hNo14 hH hLow hSpokes hAlpha K
  omega

open Classical in
theorem no_eleven_with_eight_retained_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {J : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 3) (hRetain : 8 ≤ bareContacts G (J \ H) u) : False := by
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  exact no_eleven_retaining_seven_low_eight_total hG hNo14 hH hLow hSpokes hAlpha
    hu hJ hJ11 hWidth (by omega) (by omega)
open Classical in
theorem eight_ten_bare_row_dominates
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u x : Fin 67} (hu : u ∈ eightTenHighs G H) (hx : x ∉ bareRow G u) :
    ∃ y ∈ bareRow G u, G.Adj x y := by
  obtain ⟨huH, hu8, hu10⟩ := mem_filter.mp hu
  by_contra! hMiss
  let B := bareRow G u
  let J := insert x B
  have hJ : G.IsIndepSet J := indep_insert_of_misses (bare_row_independent u) hMiss
  have hJ11 : J.card = 11 := by
    rw [show J = insert x B from rfl, card_insert_of_notMem hx, bare_row_card, hu10]
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hWidth : (J ∩ H).card ≤ 3 := by
    have hSub : J ∩ H ⊆ insert x (B ∩ H) := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with rfl | hvB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, hvH⟩)
    exact (card_le_card hSub).trans ((card_insert_le _ _).trans (by omega))
  have hBKeep : bareContacts G (B \ H) u = 8 := by
    have hPart := card_sdiff_add_card_inter B H
    have hCard := bare_row_card (G := G) u
    change B.card = bareDegree G u at hCard
    change ((B \ H).filter (Bare G u)).card = _
    have hAll : ∀ v ∈ B \ H, Bare G u v := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2
    rw [filter_eq_self.mpr hAll]
    omega
  have hKeep : bareContacts G (B \ H) u ≤ bareContacts G (J \ H) u :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _)))
  exact no_eleven_with_eight_retained_spokes hG hNo14 hH hLow hSpokes hAlpha
    huH hJ hJ11 hWidth (by omega)

open Classical in
theorem eight_ten_pure_direct
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) : PureAt G u := by
  intro x hadj
  by_contra hBare
  have hx : x ∉ bareRow G u := fun hx => hBare (mem_filter.mp hx).2
  obtain ⟨y, hy, hxy⟩ := eight_ten_bare_row_dominates hG hNo14 hH hLow hSpokes hAlpha hu hx
  exact (mem_filter.mp hy).2.2 ⟨x, hadj.symm, hxy⟩

open Classical in
theorem eight_spokes_meet_independent_high_triple
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {T : Finset (Fin 67)} (hT : G.IsIndepSet T) (hTH : T ⊆ H) (hT3 : T.card = 3) :
    ∃ x ∈ T, ∃ y ∈ bareRow G u \ H, G.Adj x y := by
  by_contra! hMiss
  let C := bareRow G u \ H
  have hC : G.IsIndepSet C := (bare_row_independent u).mono (by
    intro x hx
    exact mem_sdiff.mp hx |>.1)
  have hC8 : C.card = 8 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    have hPart := card_sdiff_add_card_inter (bareRow G u) H
    have hRow := bare_row_card (G := G) u
    change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
    change (bareRow G u \ H).card = 8
    omega
  have hDis : Disjoint T C := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (hTH hx)
  let J := T ∪ C
  have hJ : G.IsIndepSet J := by
    intro x hx y hy hxy hadj
    rcases mem_union.mp (show x ∈ J from hx) with hxT | hxC
    · rcases mem_union.mp (show y ∈ J from hy) with hyT | hyC
      · exact hT hxT hyT hxy hadj
      · exact hMiss x hxT y hyC hadj
    · rcases mem_union.mp (show y ∈ J from hy) with hyT | hyC
      · exact hMiss y hyT x hxC hadj.symm
      · exact hC hxC hyC hxy hadj
  have hJ11 : J.card = 11 := by
    change (T ∪ C).card = 11
    rw [card_union_of_disjoint hDis, hT3, hC8]
  have hWidth : (J ∩ H).card ≤ 3 := by
    rw [← hT3]
    apply card_le_card
    intro x hx
    obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
    exact (mem_union.mp hxJ).resolve_right fun hxC => (mem_sdiff.mp hxC).2 hxH
  have hRetain : 8 ≤ bareContacts G (J \ H) u := by
    rw [← hC8]
    apply card_le_card
    intro y hy
    obtain ⟨hyB, hyH⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ hy, hyH⟩, (mem_filter.mp hyB).2⟩
  exact no_eleven_with_eight_retained_spokes hG hNo14 hH hLow hSpokes hAlpha
    hu hJ hJ11 hWidth hRetain

#print axioms eight_spokes_meet_independent_high_triple

#print axioms no_eleven_with_eight_retained_spokes
#print axioms eight_ten_bare_row_dominates
#print axioms eight_ten_pure_direct

open Classical in
theorem ten_seven_low_neighbor_bare
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 10) (hc : spokes G H u = 7)
    (hx : x ∉ H) (hux : G.Adj u x) : Bare G u x := by
  by_contra hBare
  let B := bareRow G u
  let J := insert x B
  have hxB : x ∉ B := fun h => hBare (mem_filter.mp h).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses (bare_row_independent u) fun y hy hxy =>
    (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩
  have hB10 : B.card = 10 := (bare_row_card u).trans hb
  have hJ11 : J.card = 11 := by
    change (insert x B).card = 11
    rw [card_insert_of_notMem hxB, hB10]
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hWidth : (J ∩ H).card ≤ 3 := by
    have hSub : J ∩ H ⊆ B ∩ H := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyB
      · exact (hx hyH).elim
      · exact mem_inter.mpr ⟨hyB, hyH⟩
    have := card_le_card hSub
    omega
  have hSub : B ⊆ J.filter (Bare G u) := fun y hy =>
    mem_filter.mpr ⟨mem_insert_of_mem hy, (mem_filter.mp hy).2⟩
  have hTotal : B.card ≤ bareContacts G J u := card_le_card hSub
  have hSubLow : B \ H ⊆ (J \ H).filter (Bare G u) := by
    intro y hy
    obtain ⟨hyB, hyH⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hyB, hyH⟩, (mem_filter.mp hyB).2⟩
  have hRetain : (B \ H).card ≤ bareContacts G (J \ H) u := card_le_card hSubLow
  have hPart := card_sdiff_add_card_inter B H
  exact no_eleven_retaining_seven_low_eight_total hG hNo14 hH hLow hSpokes hAlpha
    hu hJ hJ11 hWidth (by omega) (by omega)

#print axioms no_eleven_retaining_seven_low_eight_total
#print axioms ten_seven_low_neighbor_bare

end Erdos151.Order67.ThirteenHighThirteen
