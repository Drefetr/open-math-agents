import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeThirdGrade
/-! A ten-five high hitting the third has precisely four old neighbours. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_R_hits_third_old_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hyW : y ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqy : q ≠ y) (hqz : q ≠ z) (hyz : y ≠ z) (hNotAdj : ¬ G.Adj q y)
    (hq10 : bareDegree G q = 10) (hq5 : spokes G H q = 5)
    (hqzBare : Bare G q z) :
    let S := H.filter (Bare G p)
    (S.filter (Bare G q)).card = 4 ∧
      H.filter (Bare G q) = insert z (S.filter (Bare G q)) ∧
      bareDegree G z ≤ 9 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hqH := (mem_sdiff.mp hqW).1
  have hzH := (mem_sdiff.mp hzW).1
  have hzS : z ∉ S := fun h => (mem_sdiff.mp hzW).2 (mem_insert_of_mem h)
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
  have hWset : W = {q,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp [hqy,hqz,hyz,hW3]
  have hEq : H.filter (Bare G q) = insert z (S.filter (Bare G q)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hxS,hqx⟩)
      · have hxp : x ≠ p := fun he => hNotP (he ▸ hqx)
        have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
        rw [hWset] at hxW
        simp only [mem_insert,mem_singleton] at hxW
        rcases hxW with rfl | rfl | rfl
        · exact (hqx.1.ne rfl).elim
        · exact (hNotAdj hqx.1).elim
        · exact mem_insert_self _ _
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hzH,hqzBare⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have hHigh5 : (H.filter (Bare G q)).card = 5 := by
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change (H.filter (Bare G q)).card + spokes G H q = bareDegree G q at hcut
    omega
  have hzNot : z ∉ S.filter (Bare G q) := fun h => hzS (mem_filter.mp h).1
  rw [hEq,card_insert_of_notMem hzNot] at hHigh5
  have hz9 := rank_eleven_unique_small_hub_two_spoke_third_grade_le_nine
    c hH hAlpha hpH hp11 hp2 hUnique hqW hyW hzW hqy hqz hyz hNotAdj hq10 (by omega) hqzBare
  have hS4 : (S.filter (Bare G q)).card = 4 := by omega
  exact ⟨hS4,hEq,hz9⟩
#print axioms rank_eleven_unique_small_hub_two_spoke_R_hits_third_old_row
end Erdos151.Order67
