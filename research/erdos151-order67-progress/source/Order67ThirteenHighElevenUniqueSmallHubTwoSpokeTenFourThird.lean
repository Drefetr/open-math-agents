import Order67ThirteenHighElevenUniqueSmallHubExteriorDeficient
/-! A ten-four exterior high must see the third exterior vertex. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_ten_four_hits_third
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hrW : r ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqr : q ≠ r) (hqz : q ≠ z) (hrz : r ≠ z)
    (hNotAdj : ¬ G.Adj q r) (hq10 : bareDegree G q = 10)
    (hq4 : spokes G H q ≤ 4) : Bare G q z := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let D := S.filter (fun x => spokes G H x ≠ 7)
  have hqH := (mem_sdiff.mp hqW).1
  have hNotP : ¬ Bare G q p := by
    intro h
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare h⟩))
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
  obtain ⟨hSub,hD5⟩ := rank_eleven_unique_small_hub_exterior_row_contacts_deficient
    c hH hAlpha hpH hp11 hp2 hUnique hqW
  have hHigh : 6 ≤ (H.filter (Bare G q)).card := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change (H.filter (Bare G q)).card + spokes G H q = bareDegree G q at hcut
    omega
  by_contra hn
  have hBound : H.filter (Bare G q) ⊆ D := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact hSub (mem_filter.mpr ⟨hxS,hqx⟩)
    · have hxp : x ≠ p := fun he => hNotP (he ▸ hqx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      rw [hWset] at hxW
      simp only [mem_insert,mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact (hqx.1.ne rfl).elim
      · exact (hNotAdj hqx.1).elim
      · exact (hn hqx).elim
  have hh := card_le_card hBound
  change D.card ≤ 5 at hD5
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_ten_four_hits_third
end Erdos151.Order67
