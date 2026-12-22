import Order67PEmptyEightGradeCaps
import Order67PEmptyRawGradeBudget
import Order67PEmptyLowIndependence

/-! Exact terminals of the eight-spoke cone when the spoke class has size seven or eight. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_seven_or_eight_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter fun y => spokes G H y = 8).card)
    (hCountUpper : (H.filter fun y => spokes G H y = 8).card ≤ 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + U.card + 2 ≤
        2 * (J ∩ U).card := by
  let U := H.filter fun y => spokes G H y = 8
  have hU7 : 7 ≤ U.card := hCount
  have hU8 : U.card ≤ 8 := hCountUpper
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_eight_spoke_count_ge_seven
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv hMiss
  let k := (J ∩ U).card
  let t := (J ∩ H).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let E := bareRemainingExcess G H J u
  let D := ∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
  let B := ∑ x ∈ J, bareDegree G x
  change t + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  have hk : k ≤ t := card_le_card (fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩)
  have hkU : k + 1 ≤ U.card := by
    have hs : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hLe := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U)] at hLe
    change k ≤ U.card - 1 at hLe
    omega
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * t + δ at hRaw
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + δ + E + D ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    rw [if_pos hu8] at hm
    change f + U.card + r + δ + E + D ≤ 5 * J.card + 27 + 2 * k at hm
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    have := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have hm := hMark 84 hf
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + t = J.card at hPart
    have hrLe : r ≤ (J \ H).card := card_filter_le _ _
    exact ⟨J,hJ,hLocal,hvJ,huJ,hn,by omega,by omega,
      by change δ + E + D + U.card + 2 ≤ 2*k; omega⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    have := hMark 95 hf
    omega

#print axioms noP_seven_or_eight_missed_high_terminal

open Classical in
theorem noP_eight_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card := by
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hSlack⟩ :=
    noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow
      hSpokes hAlpha hP (by omega) hCount.le hu hu8 hv hMiss
  rw [hCount] at hSlack
  exact ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,by omega⟩

#print axioms noP_eight_missed_high_terminal

open Classical in
theorem noP_seven_or_eight_mixed_edge_forces_low_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter fun y => spokes G H y = 8).card)
    (hCountUpper : (H.filter fun y => spokes G H y = 8).card ≤ 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y := by
  let U := H.filter fun x => spokes G H x = 8
  let C := (lows H).filter (Bare G u)
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hC : C.card = 8 := hu8
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x :=
    fun h => (mem_filter.mp hx).2.2 ⟨v,huv.symm,h⟩
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,hr,hSlack⟩ :=
    noP_seven_or_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hCountUpper hu hu8 hv hMiss
  have hK : 5 ≤ (J ∩ U).card := by
    change _ + _ + _ + U.card + 2 ≤ 2 * (J ∩ U).card at hSlack
    have hU7 : 7 ≤ U.card := hCount
    omega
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
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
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

#print axioms noP_seven_or_eight_mixed_edge_forces_low_triple

open Classical in
theorem noP_eight_mixed_edge_forces_low_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y :=
  noP_seven_or_eight_mixed_edge_forces_low_triple hG hNo14 hH hLow
    hSpokes hAlpha hP (by omega) hCount.le hu hu8 hv hv8 huv

#print axioms noP_eight_mixed_edge_forces_low_triple

open Classical in
theorem noP_maximum_retained_spokes_le_count_sub_five_of_low_triple
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {y : Fin 67} (hy : y ∉ H)
    (hy3 : 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ (H.filter (fun x => spokes G H x = 8)).card - 5 := by
  let U := H.filter fun x => spokes G H x = 8
  have hK : (I ∩ U).card ≤ U.card := card_le_card inter_subset_right
  by_contra! hr
  change U.card - 5 < bareContacts G (I \ H) u at hr
  have hF := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hMark := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI hF
  change 95 + U.card + bareContacts G (I \ H) u + _ + bareRemainingExcess G H I u
    + _ ≤ 5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMark
  by_cases hu8 : spokes G H u = 8
  · rw [if_pos hu8] at hMark
    have hs : I ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxI,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ hxI),hxU⟩
    have hLe := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U)] at hLe
    change (I ∩ U).card ≤ U.card - 1 at hLe
    omega
  · rw [if_neg hu8] at hMark
    have hAll : I ∩ U = U :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hUI : U ⊆ I := by
      intro x hx
      exact (mem_inter.mp (hAll.symm ▸ hx)).1
    have hTriple : 3 ≤ bareContacts G I y :=
      hy3.trans (card_le_card (filter_subset_filter (Bare G y) hUI))
    have hyL : y ∈ lows H := mem_sdiff.mpr ⟨mem_univ y,hy⟩
    have hOne := single_le_sum (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) hyL
    have hEx := low_excess_le_remaining_at_high hI hu
    omega

#print axioms noP_maximum_retained_spokes_le_count_sub_five_of_low_triple

open Classical in
theorem noP_eight_no_maximum_retaining_four_of_low_triple
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {y : Fin 67} (hy : y ∉ H)
    (hy3 : 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 3 := by
  have hCap := noP_maximum_retained_spokes_le_count_sub_five_of_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hy hy3 hI hI13 hu huI
  omega

#print axioms noP_eight_no_maximum_retaining_four_of_low_triple

open Classical in
theorem noP_seven_no_maximum_retaining_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 3 := by
  let U := H.filter fun y => spokes G H y = 8
  have hU : U.card = 7 := hCount
  have hK : (I ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hMark := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI hFloor
  change 95 + U.card + bareContacts G (I \ H) u + _ + _ + _ ≤
    5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMark
  by_cases hu8 : spokes G H u = 8
  · rw [if_pos hu8] at hMark
    have hs : I ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxI,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ hxI),hxU⟩
    have hLe := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U)] at hLe
    omega
  · rw [if_neg hu8] at hMark
    omega

#print axioms noP_seven_no_maximum_retaining_four

open Classical in
theorem noP_seven_mixed_maximum_retains_at_most_two
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 2 := by
  obtain ⟨y,hy,hy3⟩ := noP_seven_or_eight_mixed_edge_forces_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge (by omega) hv hv8 hw hw8 hvw
  have hCap := noP_maximum_retained_spokes_le_count_sub_five_of_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hy hy3 hI hI13 hu huI
  omega

#print axioms noP_seven_mixed_maximum_retains_at_most_two

end Erdos151.Order67.ThirteenHighThirteen
