import Order67PEmptyEightIsolatedBudget
import Order67PEmptyEightMixedGrade

/-! Marked ten-set exclusion in the isolated seven-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_seven_isolated_no_ten_retaining_four_without_U
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u ≠ 8)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hDis : Disjoint I (H.filter fun y => spokes G H y = 8))
    (hRetain : 4 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let C := (I \ H).filter (Bare G u)
  have hU : U.card = 7 := hCount
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  have hR : 4 ≤ r + m := by
    have hCsub : C ⊆ I := (filter_subset _ _).trans sdiff_subset
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIH,hux⟩ := mem_filter.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIH).2⟩,hux⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    have hC : 4 ≤ C.card := hRetain
    omega
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ I := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxJ,fun h => disjoint_left.mp hDis h hxU⟩
    exact (card_le_card hSub).trans hGain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark := noP_isolated_marked_budget_by_count
    hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
  rw [if_neg hu8] at hMark
  change effective G J + r + _ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + 0 at hMark
  have hRanks : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn | hn
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    omega
  · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    omega

#print axioms noP_seven_isolated_no_ten_retaining_four_without_U

open Classical in
private theorem seven_isolated_X_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13) (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u ≠ 8) :
    let U := H.filter fun y => spokes G H y = 8
    Disjoint (bareRow G u) U ∧ bareDegree G u ≤ spokes G H u + 5 ∧
      bareContacts G (bareRow G u \ H) u = spokes G H u := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hDis : Disjoint A U := disjoint_left.mpr fun x hx hxU =>
    hIso x (mem_filter.mp hxU).1 (mem_filter.mp hxU).2 u hu (mem_filter.mp hx).2.1.symm
  have hSub : A ∩ H ⊆ (H \ U).erase u := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp hxA).2.1.ne.symm,
      mem_sdiff.mpr ⟨hxH,fun h => disjoint_left.mp hDis hxA h⟩⟩
  have huX : u ∈ H \ U := mem_sdiff.mpr ⟨hu,fun h => hu8 (mem_filter.mp h).2⟩
  have hLe := card_le_card hSub
  rw [card_erase_of_mem huX,card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH] at hLe
  have hU : U.card = 7 := hCount
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  refine ⟨hDis,by omega,?_⟩
  unfold bareContacts spokes lows
  congr 1
  ext x
  simp only [bareRow,mem_filter,mem_sdiff,mem_univ,true_and]
  tauto

open Classical in
theorem noP_seven_isolated_bare_degree_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    ∀ u, bareDegree G u ≤ 9 := by
  intro u
  by_cases hu : u ∈ H
  · by_cases hu8 : spokes G H u = 8
    · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
    · by_contra! h
      obtain ⟨hGrade,_⟩ := noP_grade_caps_of_eight_spoke_count_ge_seven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
      have hEx := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow
        hSpokes hAlpha hP hCount.ge (by omega) hu
      have hb : bareDegree G u = 10 := by have := hGrade u hu; omega
      obtain ⟨hDis,hC,hRet⟩ := seven_isolated_X_row hH hCount hIso hu hu8
      exact noP_seven_isolated_no_ten_retaining_four_without_U hG hNo14 hH hLow
        hSpokes hAlpha hP hCount hIso hu hu8 (bare_row_independent u)
        ((bare_row_card u).trans hb) hDis (by omega)
  · exact (hLow u hu).trans (by decide)

#print axioms noP_seven_isolated_bare_degree_le_nine

open Classical in
theorem noP_seven_isolated_grade_nine_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) :
    ∀ v, G.Adj u v → Bare G u v := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hu8 : spokes G H u ≠ 8 := by
    intro he
    have hEmpty : A ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hIso u hu he x (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2.1
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    rw [hEmpty,card_empty,he,hu9] at hCut
    omega
  obtain ⟨hDis,hC,hRet⟩ := seven_isolated_X_row hH hCount hIso hu hu8
  intro v huv
  by_contra hNonbare
  let I := insert v A
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hvU : v ∉ U := fun h =>
    hIso v (mem_filter.mp h).1 (mem_filter.mp h).2 u hu huv.symm
  have hInd : G.IsIndepSet I := indep_insert_of_misses (bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hI10 : I.card = 10 := by
    change (insert v A).card = 10
    rw [card_insert_of_notMem hvA,show A.card = 9 from (bare_row_card u).trans hu9]
  have hIDis : Disjoint I U := disjoint_left.mpr fun x hx hxU => by
    rcases mem_insert.mp hx with rfl | hx
    · exact hvU hxU
    · exact disjoint_left.mp hDis hx hxU
  have hSub : A \ H ⊆ I \ H :=
    sdiff_subset_sdiff_left H (subset_insert _ _)
  have hLe := card_le_card (filter_subset_filter (Bare G u) hSub)
  change bareContacts G (A \ H) u ≤ bareContacts G (I \ H) u at hLe
  change bareContacts G (A \ H) u = spokes G H u at hRet
  exact noP_seven_isolated_no_ten_retaining_four_without_U hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso hu hu8 hInd hI10 hIDis (by omega)

#print axioms noP_seven_isolated_grade_nine_pure

end Erdos151.Order67.ThirteenHighThirteen
