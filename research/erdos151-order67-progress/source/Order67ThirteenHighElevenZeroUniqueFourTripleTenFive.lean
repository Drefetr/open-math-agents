import Order67ThirteenHighElevenZeroUniqueFourHasTriple
import Order67ThirteenHighElevenZeroUniqueFourTripleTenColumn

/-! The exterior triple at the four-spoke hub has a ten-five member in the large column. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_triple_has_ten_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    ∃ U ⊆ W, G.IsIndepSet U ∧ U.card = 3 ∧
      ∃ w ∈ U, bareDegree G w = 10 ∧ spokes G H w = 5 ∧ bareContacts G S w = 3 := by
  intro S W
  obtain ⟨U,hSub,hU,hU3,hSum⟩ := rank_eleven_zero_unique_four_has_exterior_triple
    c hH hAlpha hZero hpH hp11 hp4 hUnique
  have hUinfo (x : Fin 67) (hx : x ∈ U) : x ∈ H ∧ x ≠ p := by
    obtain ⟨hxH,hxNot⟩ := mem_sdiff.mp (hSub hx)
    exact ⟨hxH,fun he => hxNot (he ▸ mem_insert_self _ _)⟩
  obtain ⟨w,hw,hw10⟩ : ∃ w ∈ U, bareDegree G w = 10 := by
    by_contra! hn
    have hb := sum_le_sum (s := U) (f := bareDegree G) (g := fun _ => 9) (fun x hx => by
      have hc := hUnique x (hUinfo x hx).1 (hUinfo x hx).2
      have hNe := hn x hx
      omega)
    rw [sum_const,smul_eq_mul,hU3] at hb
    omega
  have hCol : bareContacts G S w = 3 := rank_eleven_zero_unique_four_triple_ten_column
    c hH hAlpha hZero hpH hp11 hp4 hUnique hU hU3 hSub hw hw10
  have hwH := (hUinfo w hw).1
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hReverse : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp (hSub hw)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hReverse⟩))
  have hwNot6 : spokes G H w ≠ 6 := by
    intro hw6
    obtain ⟨J,hJ,hwJ,_,_,_,hTypes,hKeep,hCross⟩ :=
      rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
        c hH hAlpha hZero p hUnique hNotP hwH hw10 hw6
    have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
    rw [hEmpty,sdiff_empty] at hTypes
    have hpJ : p ∉ J := by
      intro h
      rcases hTypes p (mem_inter.mpr ⟨h,hpH⟩) with ht | ht <;> omega
    have hpSpace : p ∈ ((H \ isolates G H) \ J).erase w := by
      simp [hEmpty,hpH,hpJ,(hUinfo w hw).2.symm]
    have hAtP := hCross p hpSpace
    rw [hEmpty,sdiff_empty] at hAtP
    have hNbr : S.filter (Bare G w) ⊆ (J ∩ H).filter (Bare G p) := by
      intro x hx
      obtain ⟨hxS,hwx⟩ := mem_filter.mp hx
      obtain ⟨hxH,hpx⟩ := mem_filter.mp hxS
      have hxJ := hKeep (mem_filter.mpr ⟨hxH,hwx⟩)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hpx⟩
    have h := card_le_card hNbr
    change bareContacts G S w ≤ bareContacts G (J ∩ H) p at h
    omega
  have hGrade := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hwH
  have hNeighbors : H.filter (Bare G w) ⊆ S.filter (Bare G w) ∪ (W \ U) := by
    intro x hx
    obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hwx⟩)
    · have hxp : x ≠ p := fun he => hNotP (he ▸ hwx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,by simp [hxp,hxS]⟩
      have hxU : x ∉ U := fun h => hU hw h hwx.1.ne hwx.1
      exact mem_union_right _ (mem_sdiff.mpr ⟨hxW,hxU⟩)
  have hRest : (W \ U).card = 2 := by
    have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
    have hS7 : S.card = 7 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    rw [card_sdiff_of_subset hSub]
    change (H \ insert p S).card - U.card = 2
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS7,hH,hU3]
  have hBound := (card_le_card hNeighbors).trans (card_union_le _ _)
  change bareContacts G H w ≤ bareContacts G S w + (W \ U).card at hBound
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) w
  rw [hRow] at hCut
  exact ⟨U,hSub,hU,hU3,w,hw,hw10,by omega,hCol⟩

#print axioms rank_eleven_zero_unique_four_triple_has_ten_five
end Erdos151.Order67
