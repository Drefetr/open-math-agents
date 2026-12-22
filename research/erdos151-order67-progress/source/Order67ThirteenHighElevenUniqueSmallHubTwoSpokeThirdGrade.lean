import Order67ThirteenHighElevenUniqueSmallHubTwoSpokeRThird
/-! The third exterior high has grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_two_spoke_third_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q y z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hqW : q ∈ H \ insert p (H.filter (Bare G p)))
    (hyW : y ∈ H \ insert p (H.filter (Bare G p)))
    (hzW : z ∈ H \ insert p (H.filter (Bare G p)))
    (hqy : q ≠ y) (hqz : q ≠ z) (hyz : y ≠ z) (hNotAdj : ¬ G.Adj q y)
    (hq10 : bareDegree G q = 10) (hq5 : spokes G H q ≤ 5)
    (hqzBare : Bare G q z) : bareDegree G z ≤ 9 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let D := S.filter (fun x => spokes G H x ≠ 7)
  let X := S.filter (Bare G q)
  let Z := S.filter (Bare G z)
  have hqH := (mem_sdiff.mp hqW).1
  have hzH := (mem_sdiff.mp hzW).1
  have hzp : z ≠ p := fun he => (mem_sdiff.mp hzW).2 (he ▸ mem_insert_self _ _)
  have hNotPq : ¬ Bare G q p := by
    intro h
    exact (mem_sdiff.mp hqW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hqH,flipBare h⟩))
  have hNotPz : ¬ Bare G z p := by
    intro h
    exact (mem_sdiff.mp hzW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hzH,flipBare h⟩))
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
  obtain ⟨hXsub,hD5⟩ := rank_eleven_unique_small_hub_exterior_row_contacts_deficient
    c hH hAlpha hpH hp11 hp2 hUnique hqW
  obtain ⟨hZsub,_⟩ := rank_eleven_unique_small_hub_exterior_row_contacts_deficient
    c hH hAlpha hpH hp11 hp2 hUnique hzW
  change X ⊆ D at hXsub
  change Z ⊆ D at hZsub
  change D.card ≤ 5 at hD5
  have hQbound : H.filter (Bare G q) ⊆ X ∪ {z} := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hqx⟩)
    · have hxp : x ≠ p := fun he => hNotPq (he ▸ hqx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      rw [hWset] at hxW
      simp only [mem_insert,mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact (hqx.1.ne rfl).elim
      · exact (hNotAdj hqx.1).elim
      · exact mem_union_right _ (mem_singleton_self _)
  have hX4 : 4 ≤ X.card := by
    have h := (card_le_card hQbound).trans (card_union_le _ _)
    simp only [card_singleton] at h
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
    rw [hrow] at hcut
    change (H.filter (Bare G q)).card + spokes G H q = bareDegree G q at hcut
    omega
  have hZavoid : Z ⊆ D \ X := by
    intro x hx
    refine mem_sdiff.mpr ⟨hZsub hx,?_⟩
    intro hxX
    have hqx := (mem_filter.mp hxX).2
    have hzx := (mem_filter.mp hx).2
    exact hqzBare.2 ⟨x,hqx.1.symm,hzx.1.symm⟩
  have hZ1 : Z.card ≤ 1 := by
    have h := card_le_card hZavoid
    have hc := card_sdiff_add_card_inter D X
    rw [inter_eq_right.mpr hXsub] at hc
    omega
  have hZbound : H.filter (Bare G z) ⊆ Z ∪ {q,y} := by
    intro x hx
    obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hzx⟩)
    · have hxp : x ≠ p := fun he => hNotPz (he ▸ hzx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      rw [hWset] at hxW
      simp only [mem_insert,mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact mem_union_right _ (by simp)
      · exact mem_union_right _ (by simp)
      · exact (hzx.1.ne rfl).elim
  have hHigh3 : bareContacts G H z ≤ 3 := by
    have hh := (card_le_card hZbound).trans (card_union_le _ _)
    have hpair : ({q,y} : Finset (Fin 67)).card = 2 := by simp [hqy]
    rw [hpair] at hh
    change (H.filter (Bare G z)).card ≤ _ at hh
    change (H.filter (Bare G z)).card ≤ 3
    omega
  have hMax := hUnique z hzH hzp
  by_contra hn
  have hz10 : bareDegree G z = 10 := by omega
  have hCap := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hzH hz10
  obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) z
  rw [hrow] at hcut
  change bareContacts G H z + spokes G H z = bareDegree G z at hcut
  omega
#print axioms rank_eleven_unique_small_hub_two_spoke_third_grade_le_nine
end Erdos151.Order67
