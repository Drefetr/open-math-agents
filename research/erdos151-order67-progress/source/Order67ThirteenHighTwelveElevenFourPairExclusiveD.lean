import Order67ThirteenHighTwelveElevenFourPairOutsideDSuccessor

/-! The common high graph has one D; all exclusive spokes are D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_pair_row_exclusive_d
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hq : q ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) :
    (∀ x ∈ (bareRow G u ∩ H) \ (bareRow G v ∩ H), bareDegree G x = 10 ∧ spokes G H x = 6) ∧
    (∀ x ∈ (bareRow G v ∩ H) \ (bareRow G u ∩ H), bareDegree G x = 10 ∧ spokes G H x = 6) ∧
    (∀ x ∈ ((bareRow G u ∩ H) ∩ (bareRow G v ∩ H)).erase q, bareDegree G x = 9 ∧ spokes G H x = 7) := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  have hSatU := rank_twelve_eleven_four_pair_row_saturated c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4
  have hSatV := rank_twelve_eleven_four_pair_row_saturated c hH hAlpha hSpokes
    hvH hv11 hv4 huH (Ne.symm hvu) hu11 hu4
  change C.card = 5 ∧ (∑ x ∈ U, (7 - spokes G H x)) = 3 ∧ _ at hSatU
  have hCommonA : ∀ x ∈ C.erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
    intro x hx
    have hxq := ne_of_mem_erase hx
    have hxC := mem_of_mem_erase hx
    have hxU := (mem_inter.mp hxC).1
    rcases hSatU.2.2 x hxU with hp | hp
    · exact hp
    · have he := rank_twelve_eleven_four_pair_common_d_unique c hH hAlpha hSpokes
        huH hu11 hu4 hvH hvu hv11 hv4 hxC hp.1 hp.2 hq hq10 hq6
      exact False.elim (hxq he)
  have hRow (P Q : Finset (Fin 67)) (hP7 : P.card = 7) (hC5 : (P ∩ Q).card = 5)
      (hqC : q ∈ P ∩ Q) (hDelta : (∑ x ∈ P, (7 - spokes G H x)) = 3)
      (hTypes : ∀ x ∈ P, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 6))
      (hCommonA : ∀ x ∈ (P ∩ Q).erase q, bareDegree G x = 9 ∧ spokes G H x = 7) :
      ∀ x ∈ P \ Q, bareDegree G x = 10 ∧ spokes G H x = 6 := by
    let D := P.filter (fun x => spokes G H x = 6)
    have hInd : (∑ x ∈ P, (7 - spokes G H x)) = D.card := by
      calc
        _ = ∑ x ∈ P, (if spokes G H x = 6 then 1 else 0) := by
          apply sum_congr rfl
          intro x hx
          rcases hTypes x hx with hp | hp <;> simp [hp.2]
        _ = _ := by rw [← sum_filter]; simp [D]
    have hD3 : D.card = 3 := by omega
    have hqD : q ∈ D := mem_filter.mpr ⟨ (mem_inter.mp hqC).1, hq6 ⟩
    have hDminus2 : (D.erase q).card = 2 := by rw [card_erase_of_mem hqD, hD3]
    have hDiff2 : (P \ Q).card = 2 := by
      have hc := card_sdiff_add_card_inter P Q
      omega
    have hDsub : D.erase q ⊆ P \ Q := by
      intro x hx
      have hxq := ne_of_mem_erase hx
      have hxD := mem_of_mem_erase hx
      have hxP := (mem_filter.mp hxD).1
      have hx6 := (mem_filter.mp hxD).2
      have hxQ : x ∉ Q := by
        intro hxQ
        have hxA := hCommonA x (mem_erase.mpr ⟨ hxq, mem_inter.mpr ⟨ hxP, hxQ ⟩ ⟩)
        omega
      exact mem_sdiff.mpr ⟨ hxP, hxQ ⟩
    have hEq : D.erase q = P \ Q := eq_of_subset_of_card_le hDsub (by omega)
    intro x hx
    have hxD := mem_of_mem_erase (hEq.symm ▸ hx)
    have hxP := (mem_filter.mp hxD).1
    have hx6 := (mem_filter.mp hxD).2
    rcases hTypes x hxP with hp | hp <;> omega
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hVU : V ∩ U = C := inter_comm V U
  have hCommonAV : ∀ x ∈ (V ∩ U).erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
    rw [hVU]
    exact hCommonA
  have hqVU : q ∈ V ∩ U := by rw [hVU]; exact hq
  have hDeltaV : (∑ x ∈ V, (7 - spokes G H x)) = 3 := hSatV.2.1
  exact ⟨ hRow U V hU7 hSatU.1 hq hSatU.2.1 hSatU.2.2 hCommonA,
    hRow V U hV7 (by rw [hVU]; exact hSatU.1) hqVU hDeltaV hSatV.2.2 hCommonAV, hCommonA ⟩

#print axioms rank_twelve_eleven_four_pair_row_exclusive_d
end Erdos151.Order67
