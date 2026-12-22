import Order67PEmptySixElevenGrades
import Order67PEmptySixTenSevenFinish
import Order67PEmptyEightTerminals

/-! Six-hub mixed cones force a low vertex with three hub contacts. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
        ≤ 2 * (J ∩ U).card := by
  intro U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hk⟩ :=
    noP_six_missed_high_cone_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  have hW := noP_six_missed_terminal_width hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hJ hLocal hu hu8 huJ hn ht hr hk
  rcases hW with ⟨h11,h5,h6,hk⟩ | ⟨h12,h7,h5,hk⟩
  · exfalso
    obtain ⟨hk2,_,hGrades⟩ := noP_six_missed_terminal_eleven_grades hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hJ hLocal hu hu8 huJ h11 h5 h6 hk
    have hX : (J ∩ (H \ U)).Nonempty := by
      by_contra he
      have hDisj : J ∩ H ⊆ J ∩ U := by
        intro x hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨hxJ,?_⟩
        by_contra hxU
        exact he ⟨x,mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩⟩
      have hh := card_le_card hDisj
      change (J ∩ U).card = 2 at hk2
      omega
    obtain ⟨x,hx⟩ := hX
    obtain ⟨hx10,hx7⟩ := hGrades x hx
    exact noP_six_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp (mem_inter.mp hx).2).1 hx7 hx10
  · refine ⟨J,hJ,hLocal,hvJ,huJ,h12,h7,h5,hk,?_⟩
    have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
    simp only [hu8,if_true] at hb
    change 84 + U.card + bareContacts G (J \ H) u +
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 26 + 1 + 2 * (J ∩ U).card at hb
    rw [show U.card = 6 from hCount,h5,h12] at hb
    omega

#print axioms noP_six_missed_high_terminal
open Classical in
theorem noP_six_mixed_edge_forces_low_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    ∃ y ∉ H, 3 ≤ bareContacts G (H.filter fun x => spokes G H x = 8) y := by
  let U := H.filter fun x => spokes G H x = 8
  let C := (lows H).filter (Bare G u)
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hC : C.card = 8 := hu8
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x :=
    fun h => (mem_filter.mp hx).2.2 ⟨v,huv.symm,h⟩
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,hr,hk,_⟩ :=
    noP_six_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  have hK : 4 ≤ (J ∩ U).card := by
    change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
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

#print axioms noP_six_mixed_edge_forces_low_triple

open Classical in
theorem noP_six_mixed_maximum_retains_at_most_one
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 1 := by
  obtain ⟨y,hy,hy3⟩ := noP_six_mixed_edge_forces_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hv hv8 hw hw8 hvw
  have hCap := noP_maximum_retained_spokes_le_count_sub_five_of_low_triple
    hG hNo14 hH hLow hSpokes hAlpha hP hy hy3 hI hI13 hu huI
  omega

#print axioms noP_six_mixed_maximum_retains_at_most_one

end Erdos151.Order67.ThirteenHighThirteen
