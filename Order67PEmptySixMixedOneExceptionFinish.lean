import Order67PEmptySixMixedOneExceptionLow
import Order67PEmptyEightFourStarIncidence

/-! The unique exceptional hub is excluded by contacts to the five other hubs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_mixed_terminal_four_selected_hubs_triple
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v)
    (hMU : U ⊆ H.filter (fun y => spokes G H y = 8)) (huU : u ∈ U)
    (hJ : G.IsIndepSet J) (hvJ : v ∈ J) (huJ : u ∉ J)
    (hr : bareContacts G (J \ H) u = 5) (hK : 4 ≤ (J ∩ U).card) :
    ∃ y ∉ H, 3 ≤ bareContacts G U y := by
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 8 := hu8
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x :=
    fun h => (mem_filter.mp hx).2.2 ⟨v,huv.symm,h⟩
  let D := C \ J
  have hD : D.card = 3 := by
    have hPart := card_sdiff_add_card_inter C J
    have hInt : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,lows,mem_inter,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [hInt] at hPart
    change D.card + bareContacts G (J \ H) u = C.card at hPart
    omega
  let M := H.filter fun w => w ≠ u ∧ ∀ x ∈ C, ¬ G.Adj w x
  have hvM : v ∈ M := mem_filter.mpr ⟨hv,huv.ne.symm,hMiss⟩
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  have hEvery (x : Fin 67) (hx : x ∈ J ∩ U) : 1 ≤ bareContacts G D x := by
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (hMU hxU)
    have hxv : x ≠ v := fun he => hv8 (he ▸ hx8)
    have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
    have hxMeet : ∃ y ∈ C, G.Adj x y := by
      by_contra! hn
      exact hJ hxJ hvJ hxv (hClique x (mem_filter.mpr ⟨hxH,hxu,hn⟩) v hvM hxv)
    obtain ⟨y,hy,hxy⟩ := hxMeet
    have hyH := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hyJ : y ∉ J := fun h => hJ hxJ h hxy.ne hxy
    have hBare := noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes
      hAlpha hP x hxH hx8 y hyH hxy
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hyJ⟩,hBare⟩⟩
  by_contra! hNone
  have hAtMost (y : Fin 67) (hy : y ∈ D) : bareContacts G (J ∩ U) y ≤ 1 := by
    have hyC := (mem_sdiff.mp hy).1
    have hyH := (mem_sdiff.mp (mem_filter.mp hyC).1).2
    have hBare := (mem_filter.mp hyC).2
    have hyu : Bare G y u :=
      ⟨hBare.1.symm,fun ⟨z,hzy,hzu⟩ => hBare.2 ⟨z,hzu,hzy⟩⟩
    have hSub : insert u ((J ∩ U).filter (Bare G y)) ⊆ U.filter (Bare G y) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huU,hyu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
    have hLe := card_le_card hSub
    rw [card_insert_of_notMem (fun h => huJ (mem_inter.mp (mem_filter.mp h).1).1)] at hLe
    have hUpper : bareContacts G U y < 3 := hNone y hyH
    change bareContacts G (J ∩ U) y + 1 ≤ bareContacts G U y at hLe
    omega
  have hSum := sum_le_sum hEvery
  rw [sum_const,smul_eq_mul,mul_one,sum_bareContacts_comm] at hSum
  have hUpper := sum_le_sum hAtMost
  rw [sum_const,smul_eq_mul,mul_one,hD] at hUpper
  omega

open Classical in
theorem noP_six_bare_mixed_one_exception_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    (U.filter (fun y => bareDegree G y = 8)).card ≠ 1 := by
  intro U hOne
  let E := U.filter fun y => bareDegree G y = 8
  let V := U \ E
  have hU6 : U.card = 6 := hCount
  have hV5 : V.card = 5 := by
    dsimp [V]
    rw [card_sdiff_of_subset (filter_subset _ _),hU6,show E.card = 1 from hOne]
  have hGet (x p : Fin 67) (hxH : x ∈ H) (hx8 : spokes G H x = 8)
      (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hxp : Bare G x p) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ x ∉ J ∧
        bareContacts G (J \ H) x = 5 ∧ U \ J = {x} ∧ G.IsIndepSet U ∧
        (∀ y ∉ H, bareContacts G J y ≤ 2) := by
    obtain ⟨J,hJ,hLocal,hpJ,hxJ,hn,ht,hr,hk,hBudget⟩ :=
      noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH hx8 hpH hxp
    have hpS : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
    have hk5 : (J ∩ U).card = 5 := by
      rcases hk with h4 | h5
      · have hAll := noP_six_bare_mixed_four_all_hubs_grade_nine hG hNo14 hH hLow hSpokes
          hAlpha hP hCount hx8 hJ hLocal hxJ hpS hxp hn ht hr h4 hBudget
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < E.card by change E.card = 1 at hOne; omega)
        obtain ⟨hyU,hy8⟩ := mem_filter.mp hy
        have hy9 := hAll y hyU
        omega
      · exact h5
    have hDef : (∑ y ∈ J ∩ H, (7 - spokes G H y)) ≤ 2 := by
      change _ + _ + _ + 8 ≤ 2 * (J ∩ U).card at hBudget
      omega
    obtain ⟨hO,hUI,_,_⟩ := noP_six_bare_mixed_five_geometry hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hxH hx8 hJ hxJ hpS hp8 hxp hk5
    have hRem := noP_six_bare_mixed_one_exception_remaining_zero hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hxH hx8 hJ hLocal hxJ hpS hp8 hxp hn ht hr hk5 hOne hDef
    refine ⟨J,hJ,hpJ,hxJ,hr,hO,hUI,?_⟩
    intro y hyH
    by_cases hyJ : y ∈ J
    · apply Nat.le_trans _ (show (0 : ℕ) ≤ 2 by decide)
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzJ,hyz⟩ := mem_filter.mp hz
      exact hJ hyJ hzJ hyz.1.ne hyz.1
    · exact four_star_zero_remaining_excess_bounds_omitted_low hRem hxH hxJ hyH hyJ
  obtain ⟨J,hJ,hvJ,huJ,hr,hO,hUI,_⟩ := hGet u v hu hu8 hv hv8 huv
  have hMember (x : Fin 67) (hx : x ∈ V) :
      ∃ K : Finset (Fin 67), V.erase x ⊆ K ∧ ∀ y ∉ H, bareContacts G K y ≤ 2 := by
    obtain ⟨hxU,hxE⟩ := mem_sdiff.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hxNe : bareDegree G x ≠ 8 := fun he => hxE (mem_filter.mpr ⟨hxU,he⟩)
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < bareContacts G H x by omega)
    obtain ⟨hpH,hxp⟩ := mem_filter.mp hp
    have hp8 : spokes G H p ≠ 8 := fun hh =>
      hUI hxU (mem_filter.mpr ⟨hpH,hh⟩) hxp.1.ne hxp.1
    obtain ⟨K,_,_,_,_,hKO,_,hCap⟩ := hGet x p hxH hx8 hpH hp8 hxp
    refine ⟨K,?_,hCap⟩
    intro a ha
    by_contra haK
    have haU := (mem_sdiff.mp (mem_of_mem_erase ha)).1
    have hb : a ∈ U \ K := mem_sdiff.mpr ⟨haU,haK⟩
    rw [hKO] at hb
    exact (ne_of_mem_erase ha) (mem_singleton.mp hb)
  have huV : u ∈ V := by
    have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
    refine mem_sdiff.mpr ⟨huU,?_⟩
    intro huE
    have huD := (mem_filter.mp huE).2
    have hPos : 1 ≤ bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
    omega
  have hEq : V \ J = {u} := by
    apply Subset.antisymm
    · intro x hx
      have hh : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
      rwa [hO] at hh
    · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huV,huJ⟩)
  have hPart := card_sdiff_add_card_inter V J
  rw [hEq,card_singleton,hV5,inter_comm V J] at hPart
  have hkV : 4 ≤ (J ∩ V).card := by omega
  obtain ⟨y,hyH,hy3⟩ := noP_mixed_terminal_four_selected_hubs_triple hG hNo14 hH hLow hSpokes
    hAlpha hP hu hu8 hv hv8 huv.1 (show V ⊆ U from sdiff_subset) huV hJ hvJ huJ hr hkV
  let Y := V.filter (Bare G y)
  have hY3 : 3 ≤ Y.card := hy3
  have hPick : ∃ x ∈ V, 3 ≤ (Y.erase x).card := by
    by_cases hYeq : Y = V
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
      exact ⟨x,hx,by rw [hYeq,card_erase_of_mem hx,hV5]; decide⟩
    · have hN : (V \ Y).Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro he
        exact hYeq (Subset.antisymm (filter_subset _ _) (sdiff_eq_empty_iff_subset.mp he))
      obtain ⟨x,hx⟩ := hN
      obtain ⟨hxV,hxY⟩ := mem_sdiff.mp hx
      exact ⟨x,hxV,by rwa [erase_eq_of_notMem hxY]⟩
  obtain ⟨x,hx,hx3⟩ := hPick
  obtain ⟨K,hSub,hCap⟩ := hMember x hx
  have hS : Y.erase x ⊆ K.filter (Bare G y) := by
    intro z hz
    obtain ⟨hne,hzY⟩ := mem_erase.mp hz
    obtain ⟨hzV,hyz⟩ := mem_filter.mp hzY
    exact mem_filter.mpr ⟨hSub (mem_erase.mpr ⟨hne,hzV⟩),hyz⟩
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (hx3.trans ((card_le_card hS).trans (hCap y hyH)))

#print axioms noP_six_bare_mixed_one_exception_impossible
end Erdos151.Order67.ThirteenHighThirteen
