import Order67PEmptySixMissedEleven

/-! A bare high edge from a six-hub branch hub has an order-twelve terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_high_edge_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
        ≤ 2 * (J ∩ U).card := by
  intro U
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x :=
    fun hvx => (mem_filter.mp hx).2.2 ⟨v,huv.1.symm,hvx⟩
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hk⟩ :=
    noP_six_missed_high_cone_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  have hW := noP_six_missed_terminal_width hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hJ hLocal hu hu8 huJ hn ht hr hk
  rcases hW with ⟨h11,h5,h6,hk⟩ | ⟨h12,h7,h5,hk⟩
  · exfalso
    have hSat := noP_six_missed_terminal_eleven_saturated hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hJ hLocal hu hu8 huJ h11 h5 h6 hk
    have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h11
    have hRaw := cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hf
    rw [h6,hSat.1] at hRaw
    omega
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

#print axioms noP_six_bare_high_edge_terminal


open Classical in
theorem noP_six_no_grade_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≠ 12 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hUH : U ⊆ H := filter_subset _ _
  have hv4 := noP_six_eighter_grade_twelve_spokes_le_four hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hv hb
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun hh => by
    have := (mem_filter.mp hh).2
    omega⟩
  have hSub : X.filter (Bare G v) ⊆ X.erase v := fun x hx =>
    mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm,(mem_filter.mp hx).1⟩
  have hXCap := card_le_card hSub
  rw [card_erase_of_mem hvX,hX7] at hXCap
  change bareContacts G X v ≤ 7 - 1 at hXCap
  have hSplit := bareContacts_partition (G := G) (I := H) (H := U) v
  rw [inter_eq_right.mpr hUH] at hSplit
  change bareContacts G X v + bareContacts G U v = bareContacts G H v at hSplit
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U v by omega)
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  have huv : Bare G u v :=
    ⟨hvu.1.symm,fun ⟨y,hyu,hyv⟩ => hvu.2 ⟨y,hyv,hyu⟩⟩
  obtain ⟨J,_,_,hvJ,_,_,_,_,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (hUH huU) (mem_filter.mp huU).2 hv huv
  have hDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
  rcases hk with h | h <;> omega

#print axioms noP_six_no_grade_twelve
end Erdos151.Order67.ThirteenHighThirteen
