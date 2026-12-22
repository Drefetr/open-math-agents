import Order67ThirteenHighElevenZeroUniqueThreeOldTen

/-! Exterior ten-six highs have at most two contacts to the old row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_hub_three_old_contacts_no_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hwW : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10)
    (hCount : 3 ≤ bareContacts G (H.filter (Bare G p)) w) :
    spokes G H w ≠ 6 := by
  intro hw6
  let S := H.filter (Bare G p)
  have hwH := (mem_sdiff.mp hwW).1
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hwW).2 (h ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  obtain ⟨J,_,_,_,_,_,hTypes,hKeep,hCross⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotP hwH hw10 hw6
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  rw [hEmpty,sdiff_empty] at hTypes
  have hpJ : p ∉ J := by
    intro hp
    rcases hTypes p (mem_inter.mpr ⟨hp,hpH⟩) with ht | ht <;> omega
  have hpSpace : p ∈ ((H \ isolates G H) \ J).erase w := by
    simp [hEmpty,hpH,hpJ,hwp.symm]
  have hAtP := hCross p hpSpace
  rw [hEmpty,sdiff_empty] at hAtP
  have hRetain : S.filter (Bare G w) ⊆ (J ∩ H).filter (Bare G p) := by
    intro x hx
    obtain ⟨hxS,hwx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hxS
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hxH,hwx⟩),hxH⟩,hpx⟩
  have h := card_le_card hRetain
  change bareContacts G (H.filter (Bare G p)) w ≤ bareContacts G (J ∩ H) p at h
  omega

#print axioms rank_eleven_zero_unique_hub_three_old_contacts_no_D

open Classical in
theorem rank_eleven_zero_unique_hub_independent_exterior_no_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hInd : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hwW : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10) :
    spokes G H w ≠ 6 := by
  intro hw6
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hwH := (mem_sdiff.mp hwW).1
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hwW).2 (h ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  have hSubS : H.filter (Bare G w) ⊆ S := by
    intro x hx
    obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
    by_contra hxS
    have hxp : x ≠ p := fun h => hNotP (h ▸ hwx)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
    exact hInd hwW hxW hwx.1.ne hwx.1
  have hCount : (H.filter (Bare G w)).card = 4 := by
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) w
    rw [hRow] at hCut
    change (H.filter (Bare G w)).card + spokes G H w = bareDegree G w at hCut
    omega
  have hFiltered : H.filter (Bare G w) ⊆ S.filter (Bare G w) := fun x hx =>
    mem_filter.mpr ⟨hSubS hx,(mem_filter.mp hx).2⟩
  have hle := card_le_card hFiltered
  change _ ≤ bareContacts G (H.filter (Bare G p)) w at hle
  exact rank_eleven_zero_unique_hub_three_old_contacts_no_D
    c hH hAlpha hZero hpH hp11 hUnique hwW hw10 (by omega) hw6

#print axioms rank_eleven_zero_unique_hub_independent_exterior_no_D
end Erdos151.Order67
