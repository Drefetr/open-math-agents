import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeTenFourThird
/-! An exterior ten-five missing the third high shares four old neighbours with its peer. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_ten_five_missing_third_overlap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hrW : r ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z) (hNotAdj : ¬ G.Adj q r)
    (hq10 : bareDegree G q = 10) (hq5 : spokes G H q = 5)
    (hr10 : bareDegree G r = 10) (hr5 : spokes G H r ≤ 5)
    (hqNotZ : ¬ Bare G q z) :
    4 ≤ ((H.filter (Bare G q)) ∩ (H.filter (Bare G r))).card := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let D := S.filter (fun x => spokes G H x ≠ 7)
  let X := H.filter (Bare G q)
  let Y := H.filter (Bare G r)
  have hqH := (mem_sdiff.mp hqW).1
  have hrH := (mem_sdiff.mp hrW).1
  have hNotPq : ¬ Bare G q p := by
    intro h
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare h⟩))
  have hNotPr : ¬ Bare G r p := by
    intro h
    exact (mem_sdiff.mp hrW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hrH,flipBare h⟩))
  have hW3 : W.card = 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWset : W = {q,r,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp [hqr,hqz,hrz,hW3]
  have hXOld : X ⊆ S := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    by_contra hxS
    have hxp : x ≠ p := fun he => hNotPq (he ▸ hqx)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
    rw [hWset] at hxW
    simp only [mem_insert,mem_singleton] at hxW
    rcases hxW with rfl | rfl | rfl
    · exact hqx.1.ne rfl
    · exact hNotAdj hqx.1
    · exact hqNotZ hqx
  obtain ⟨hQDef,hD5⟩ := rank_eleven_unique_small_hub_exterior_row_contacts_deficient
    c hH hAlpha hpH hp11 hp2 hUnique hqW
  obtain ⟨hRDef,_⟩ := rank_eleven_unique_small_hub_exterior_row_contacts_deficient
    c hH hAlpha hpH hp11 hp2 hUnique hrW
  change D.card ≤ 5 at hD5
  have hXsub : X ⊆ D := by
    intro x hx
    have hxS := hXOld hx
    exact hQDef (mem_filter.mpr ⟨hxS,(mem_filter.mp hx).2⟩)
  have hX5 : X.card = 5 := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change X.card + spokes G H q = bareDegree G q at hcut
    omega
  have hD5eq : D.card = 5 := by have hh := card_le_card hXsub; omega
  have hXD : X = D := eq_of_subset_of_card_le hXsub (by omega)
  have hYHigh : 5 ≤ Y.card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) r
    rw [hrow] at hcut
    change Y.card + spokes G H r = bareDegree G r at hcut
    omega
  have hYBound : Y ⊆ (S.filter (Bare G r)) ∪ {z} := by
    intro x hx
    obtain ⟨hxH,hrx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hrx⟩)
    · have hxp : x ≠ p := fun he => hNotPr (he ▸ hrx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      rw [hWset] at hxW
      simp only [mem_insert,mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact (hNotAdj hrx.1.symm).elim
      · exact (hrx.1.ne rfl).elim
      · exact mem_union_right _ (mem_singleton_self _)
  have hR4 : 4 ≤ (S.filter (Bare G r)).card := by
    have hh := (card_le_card hYBound).trans (card_union_le _ _)
    simp only [card_singleton] at hh
    omega
  have hRSub : S.filter (Bare G r) ⊆ X ∩ Y := by
    intro x hx
    have hxD := hRDef hx
    have hxX : x ∈ X := hXD.symm ▸ hxD
    have hxY : x ∈ Y := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    exact mem_inter.mpr ⟨hxX,hxY⟩
  have hh := card_le_card hRSub
  change 4 ≤ (X ∩ Y).card
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_ten_five_missing_third_overlap
end Erdos151.Order67
