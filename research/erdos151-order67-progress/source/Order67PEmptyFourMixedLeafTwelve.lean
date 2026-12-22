import Order67PEmptyFourActiveElevenFinish

/-! All bare mixed leaves have a width-seven twelve terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_leaf_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      J ∩ U = U.erase u ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 := by
  intro U
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h⟩ :=
    noP_four_mixed_leaf_two_or_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  rcases h with ⟨_,_,_,hk,_,hType,hNum,_,_⟩ | ⟨hn,ht,hr,hk,hSlack⟩
  · rw [hk] at hNum
    have hPos : 0 < ((J ∩ (H \ U)).filter (fun x => bareDegree G x = 11)).card := by
      change ((J ∩ (H \ U)).filter (fun x => bareDegree G x = 11)).card + 1 = 2 at hNum
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hxJX,hx11⟩ := mem_filter.mp hx
    have hxH := (mem_sdiff.mp (mem_inter.mp hxJX).2).1
    have hx5 : spokes G H x = 5 := by
      rcases hType x hxJX with h | h
      · omega
      · exact h.2
    have hi := noP_four_inactive_grade_eleven_spokes_le_three hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hxH hx11 (fun y hy hy8 hyx =>
        noP_four_no_active_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hy hy8 hxH
          ⟨hyx.1.symm, fun ⟨z,hz₁,hz₂⟩ => hyx.2 ⟨z,hz₂,hz₁⟩⟩ hx11)
    omega
  · have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
    have hEq : J ∩ U = U.erase u := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      · rw [card_erase_of_mem huU,show U.card = 4 from hCount]
        exact hk.ge
    exact ⟨J,hJ,hLoc,hvJ,huJ,hn,ht,hr,hEq,hSlack⟩

#print axioms noP_four_mixed_leaf_twelve
end Erdos151.Order67.ThirteenHighThirteen
