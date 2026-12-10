import Order67PEmptySixTenSevenTerminal

/-! A grade-ten seven-spoke center has one or two eight-spoke bare neighbors. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_ten_seven_leaf_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    let U := H.filter fun y => spokes G H y = 8
    1 ≤ bareContacts G U u ∧ bareContacts G U u ≤ 2 := by
  intro U
  let X := H \ U
  let A := bareRow G u
  let L := U.filter (Bare G u)
  obtain ⟨J,_,hJ,_,_,ht,hk,_,_,hKeep,_,_⟩ :=
    noP_six_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  change (J ∩ U).card = 5 at hk
  change A ∩ H ⊆ J at hKeep
  have hA3 : (A ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hX2 : (J ∩ X).card = 2 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hUH : U ⊆ H := filter_subset _ _
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff,ht,hk] at hPart
    omega
  change 1 ≤ L.card ∧ L.card ≤ 2
  have hLpos : 0 < L.card := by
    by_contra! hn
    have hz : L = ∅ := card_eq_zero.mp (by omega)
    have hSub : A ∩ H ⊆ J ∩ X := by
      intro x hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
      refine mem_inter.mpr ⟨hKeep hx,mem_sdiff.mpr ⟨hxH,?_⟩⟩
      intro hxU
      have hxL : x ∈ L := mem_filter.mpr ⟨hxU,(mem_filter.mp hxA).2⟩
      simpa [hz] using hxL
    have hh := card_le_card hSub
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hLpos
  obtain ⟨hvU,huv⟩ := mem_filter.mp hv
  obtain ⟨hvH,hv8⟩ := mem_filter.mp hvU
  have hvu : Bare G v u := ⟨huv.1.symm,fun ⟨x,hvx,hux⟩ => huv.2 ⟨x,hux,hvx⟩⟩
  obtain ⟨K,hK,_,huK,_,_,_,_,hkK,_⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hvH hv8 hu hvu
  change (K ∩ U).card = 4 ∨ (K ∩ U).card = 5 at hkK
  have hSub : L ⊆ U \ K := by
    intro x hx
    obtain ⟨hxU,hux⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxK => hK huK hxK hux.1.ne hux.1⟩
  have hBound := card_le_card hSub
  have hPart := card_sdiff_add_card_inter U K
  rw [inter_comm U K,show U.card = 6 from hCount] at hPart
  omega

#print axioms noP_six_ten_seven_leaf_count
end Erdos151.Order67.ThirteenHighThirteen
