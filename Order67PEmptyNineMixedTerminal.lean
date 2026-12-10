import Order67PEmptyGradeCaps
import Order67PEmptyQualifyingTerminal
import Order67ThirteenHighThirteenPEmptyRetention

/-! The mixed-edge terminal alternatives at nine eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_nine_mixed_terminal_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 12 ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 6 ∧
        bareContacts G (J \ H) u = 5 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u,
            (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1) ∨
      (J.card = 13 ∧ (J ∩ H).card = 9 ∧ (J ∩ U).card = 8 ∧
        bareContacts G (J \ H) u = 4 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u,
            (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0)) := by
  let U := H.filter fun y => spokes G H y = 8
  have hA : 9 ≤ U.card := hCount.ge
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hA
  obtain ⟨J,hJ,hLocal,hvJ,hSize,ht,hr,_⟩ :=
    noP_eight_spoke_qualifying_terminal_with_width hG hNo14 hH hLow hSpokes hAlpha hP
      hGrade hNear hA hu hu8 hv
      (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have huJ : u ∉ J := fun h => hJ h hvJ huv.ne huv
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let E := bareRemainingExcess G H J u
  let short := ∑ y ∈ (H \ J).erase u, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))
  have hk : k + 1 ≤ S.card := by
    have hSub : insert v (J ∩ U) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hvJ,hv⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hvU : v ∉ J ∩ U := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
    have hc := card_le_card hSub
    rw [card_insert_of_notMem hvU] at hc
    exact hc
  have hMarked (f : ℕ) (hf : f ≤ effective G J) :
      f + 9 + r + δ + E + short ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    change f + U.card + r + δ + E + short ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hm
    rw [show U.card = 9 from hCount,if_pos hu8] at hm
    exact hm
  change S.card + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  refine ⟨J,hJ,hLocal,hvJ,huJ,?_⟩
  rcases hSize with h | h
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hb := hMarked 84 hf
    have hS : S.card = 7 := by omega
    have hk6 : k = 6 := by omega
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    have hrLe : r ≤ (J \ H).card := card_le_card (filter_subset _ _)
    have hr5 : r = 5 := by omega
    exact Or.inl ⟨h,hS,hk6,hr5,show δ + E + short ≤ 1 by omega⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hb := hMarked 95 hf
    exact Or.inr ⟨h,show S.card = 9 by omega,show k = 8 by omega,show r = 4 by omega,
      show δ + E + short = 0 by omega⟩

#print axioms noP_nine_mixed_terminal_profiles

open Classical in
theorem noP_nine_maximum_mixed_terminal_U_independent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v)
    (hJ : G.IsIndepSet J) (huJ : u ∉ J) (hvJ : v ∈ J)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 8) :
    G.IsIndepSet (H.filter (fun y => spokes G H y = 8) : Finset (Fin 67)) := by
  let U := H.filter fun y => spokes G H y = 8
  let C := (ElevenHighThirteen.lows H).filter (Bare G u)
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J] at hPart
  have hU9 : U.card = 9 := hCount
  have hK8 : (J ∩ U).card = 8 := hK
  have hOmit : U \ J = {u} := by
    have hSub : ({u} : Finset (Fin 67)) ⊆ U \ J :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩)
    exact (eq_of_subset_of_card_le hSub (by simp only [card_singleton]; omega)).symm
  have hSelected (x : Fin 67) (hx : x ∈ U) (hxu : x ≠ u) : x ∈ J := by
    by_contra hn
    have hm : x ∈ U \ J := mem_sdiff.mpr ⟨hx,hn⟩
    rw [hOmit] at hm
    exact hxu (mem_singleton.mp hm)
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  have hMiss {x : Fin 67} (hx : G.Adj u x) (y : Fin 67) (hy : y ∈ C) :
      ¬ G.Adj x y := fun h => (mem_filter.mp hy).2.2 ⟨x,hx.symm,h⟩
  have noIncident (x : Fin 67) (hx : x ∈ U) (hxu : x ≠ u) (hux : G.Adj u x) : False := by
    have hvu : v ≠ u := huv.ne.symm
    have hxv : x ≠ v := fun e => hv8 (e ▸ (mem_filter.mp hx).2)
    have hxH := (mem_filter.mp hx).1
    have hxJ := hSelected x hx hxu
    have hAdj : G.Adj x v := by
      -- Each ordinary high neighbor of the centre misses its bare low row.
      exact hClique x (mem_filter.mpr ⟨hxH,hxu,hMiss hux⟩)
        v (mem_filter.mpr ⟨hv,hvu,hMiss huv⟩) hxv
    exact hJ hxJ hvJ hxv hAdj
  intro a ha b hb hab hAdj
  by_cases hau : a = u
  · subst a
    exact noIncident b hb hab.symm hAdj
  by_cases hbu : b = u
  · subst b
    exact noIncident a ha hau hAdj.symm
  exact hJ (hSelected a ha hau) (hSelected b hb hbu) hab hAdj

#print axioms noP_nine_maximum_mixed_terminal_U_independent

open Classical in
theorem noP_nine_maximum_mixed_profile_false_of_low_purity
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    (hPure : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∉ H, G.Adj x y → Bare G x y)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hWidth : (J ∩ H).card = 9)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 8)
    (hE : bareRemainingExcess G H J u = 0)
    (hShort : (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
      (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) = 0) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := J ∩ H
  let L := ElevenHighThirteen.lows H
  let e (y : Fin 67) := bareContacts G J y - 2
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hE0 : (∑ y ∈ L, e y) = 0 := by
    have hLe := low_excess_le_remaining_at_high (u := u) hJ hu
    change (∑ y ∈ L, e y) ≤ _ at hLe
    omega
  have hUS : S ∩ U = J ∩ U := by
    ext x
    constructor
    · intro h
      obtain ⟨hxS,hxU⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨(mem_inter.mp hxS).1,hxU⟩
    · intro h
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩,hxU⟩
  have hXSel : S \ U = J ∩ X := by
    ext x
    simp only [S,X,mem_inter,mem_sdiff]
    tauto
  change (J ∩ U).card = 8 at hK
  have hOne : (J ∩ X).card = 1 := by
    have hPart := card_sdiff_add_card_inter S U
    rw [hUS,hXSel] at hPart
    change (J ∩ X).card + (J ∩ U).card = (J ∩ H).card at hPart
    omega
  have hX4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 9 from hCount]
  have hXout : (X \ J).Nonempty := by
    apply card_pos.mp
    have h := card_sdiff_add_card_inter X J
    rw [inter_comm X J] at h
    omega
  obtain ⟨y,hy⟩ := hXout
  obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
  have hyOut : y ∈ (H \ J).erase u :=
    mem_erase.mpr ⟨fun he => hyU (he.symm ▸ huU),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hy2 : 2 ≤ bareContacts G S y := by
    have h := single_le_sum (f := fun z =>
      2 - bareContacts G S z - (if z ∈ U then 1 else 0))
      (fun _ _ => Nat.zero_le _) hyOut
    change (∑ z ∈ (H \ J).erase u, (2 - bareContacts G S z - (if z ∈ U then 1 else 0))) = 0 at hShort
    rw [hShort,if_neg hyU,Nat.sub_zero] at h
    omega
  have hFind : ∃ x ∈ J ∩ U, Bare G y x := by
    by_contra! hn
    have hSub : S.filter (Bare G y) ⊆ J ∩ X := by
      intro x hx
      obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
      have hxU : x ∉ U := fun h => hn x (mem_inter.mpr ⟨(mem_inter.mp hxS).1,h⟩) hyx
      rw [← hXSel]
      exact mem_sdiff.mpr ⟨hxS,hxU⟩
    have hCard : bareContacts G S y ≤ (J ∩ X).card := card_le_card hSub
    omega
  obtain ⟨x,hx,hyx⟩ := hFind
  obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hxy : Bare G x y := ⟨hyx.1.symm, fun ⟨w,hwx,hwy⟩ => hyx.2 ⟨w,hwy,hwx⟩⟩
  obtain ⟨K,hKInd,_,hyK,_,hQual⟩ :=
    noP_eight_spoke_qualifying_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      (noP_grade_caps_of_nine_eight_spoke_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1
      (noP_grade_caps_of_nine_eight_spoke_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).2
      hCount.ge hxH hx8 hyH hxy.1
  have hxK : x ∉ K := fun h => hKInd h hyK hxy.1.ne hxy.1
  have hOverlap := noP_overlap_of_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
    hJ hKInd hxH hx8 hxJ hxK hyH hyK hxy hPure
  let C := L.filter (Bare G x)
  have hRetain : (C ∩ K).card = bareContacts G (K \ H) x := by
    have hEq : C ∩ K = (K \ H).filter (Bare G x) := by
      ext z
      simp only [C,L,ElevenHighThirteen.lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    rw [hEq]
    rfl
  have hC0 : (∑ y ∈ C, e y) ≤ 0 := by
    have hLe := sum_le_sum_of_subset_of_nonneg (filter_subset (Bare G x) L)
      (f := e) (fun _ _ _ => Nat.zero_le _)
    exact hLe.trans_eq hE0
  change (J ∩ U).card + (K ∩ U).card + (C ∩ K).card ≤ U.card + 8 + ∑ y ∈ C, e y at hOverlap
  change 11 ≤ (K ∩ U).card + bareContacts G (K \ H) x at hQual
  have hU9 : U.card = 9 := hCount
  have hK8 : (J ∩ U).card = 8 := hK
  omega

#print axioms noP_nine_maximum_mixed_profile_false_of_low_purity

end Erdos151.Order67.ThirteenHighThirteen
