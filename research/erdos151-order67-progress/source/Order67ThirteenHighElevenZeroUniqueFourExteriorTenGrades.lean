import Order67ThirteenHighElevenZeroUniqueFourOldTen
import Order67ThirteenHighElevenZeroUniqueFourOldTenNeighbors

/-! All high bare neighbors of the exterior ten-five have grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_exterior_ten_neighbor_grades
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hw : w ∈ H \ insert p (H.filter (Bare G p)))
    (hCol : bareContacts G (H.filter (Bare G p)) w = 3)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10)
    (hExterior : let W := H \ insert p (H.filter (Bare G p))
      W.filter (Bare G s) = W.erase w) :
    ∀ x ∈ H.filter (Bare G w), bareDegree G x ≤ 9 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  change W.filter (Bare G s) = W.erase w at hExterior
  have hwH := (mem_sdiff.mp hw).1
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨z,hzp,hzw⟩ => hb.2 ⟨z,hzw,hzp⟩⟩
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  have hNotS : ¬ Bare G w s := by
    intro hb
    have hRev : Bare G s w := ⟨hb.1.symm,fun ⟨z,hzs,hzw⟩ => hb.2 ⟨z,hzw,hzs⟩⟩
    have hmem : w ∈ W.filter (Bare G s) := mem_filter.mpr ⟨hw,hRev⟩
    rw [hExterior] at hmem
    exact (mem_erase.mp hmem).1 rfl
  have hInd : G.IsIndepSet (W.erase w) := by
    rw [←hExterior]
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) s
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  obtain ⟨t,ht,htUnique⟩ := rank_eleven_zero_unique_four_large_column_old_ten
    c hH hAlpha hZero hpH hp11 hp4 hUnique hw hCol
  obtain ⟨_,hLarge,_⟩ := rank_eleven_zero_unique_four_columns
    c hH hAlpha hZero hpH hp11 hp4 hUnique
  change (W.filter (fun x => 3 ≤ bareContacts G S x)).card ≤ 1 at hLarge
  change bareContacts G S w = 3 at hCol
  intro x hx
  obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
  have hxp : x ≠ p := fun he => hNotP (he ▸ hwx)
  have hxw : x ≠ w := hwx.1.ne.symm
  have hxCap := hUnique x hxH hxp
  by_contra! hGT
  have hx10 : bareDegree G x = 10 := by omega
  by_cases hxS : x ∈ S
  · have hEq : x = s := (htUnique x ⟨hxS,hx10⟩).trans (htUnique s ⟨hs,hs10⟩).symm
    exact hNotS (hEq ▸ hwx)
  have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
  have hxCol : bareContacts G S x ≤ 2 := by
    by_contra! h
    have hxL : x ∈ W.filter (fun x => 3 ≤ bareContacts G S x) := mem_filter.mpr ⟨hxW,h⟩
    have hwL : w ∈ W.filter (fun x => 3 ≤ bareContacts G S x) := mem_filter.mpr ⟨hw,by omega⟩
    exact hxw (Finset.card_le_one.mp hLarge x hxL w hwL)
  have hNbr : H.filter (Bare G x) ⊆ insert w (S.filter (Bare G x)) := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    by_cases hyS : y ∈ S
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hyS,hxy⟩)
    have hyp : y ≠ p := by
      intro he
      have hxpBare : Bare G x p := he ▸ hxy
      exact hxS (mem_filter.mpr ⟨hxH,
        hxpBare.1.symm, fun ⟨z,hzp,hzx⟩ => hxpBare.2 ⟨z,hzx,hzp⟩⟩)
    by_cases hyw : y = w
    · exact mem_insert.mpr (Or.inl hyw)
    have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
    exact (hInd (mem_erase.mpr ⟨hxw,hxW⟩) (mem_erase.mpr ⟨hyw,hyW⟩) hxy.1.ne hxy.1).elim
  have h := (card_le_card hNbr).trans (card_insert_le _ _)
  change bareContacts G H x ≤ bareContacts G S x + 1 at h
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) x
  rw [hRow] at hCut
  have hRaw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
  omega

#print axioms rank_eleven_zero_unique_four_exterior_ten_neighbor_grades
end Erdos151.Order67
