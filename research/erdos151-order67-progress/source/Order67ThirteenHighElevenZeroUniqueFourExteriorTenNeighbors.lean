import Order67ThirteenHighElevenZeroUniqueFourTripleTenFive

/-! The exterior ten-five vertex sees exactly the two omitted exterior highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_exterior_ten_neighbors
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {p w : Fin 67}
    (hH : H.card = 13) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hU : G.IsIndepSet U) (hU3 : U.card = 3)
    (hSub : U ⊆ H \ insert p (H.filter (Bare G p))) (hw : w ∈ U)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hCol : bareContacts G (H.filter (Bare G p)) w = 3) :
    let W := H \ insert p (H.filter (Bare G p))
    W.filter (Bare G w) = W \ U ∧ (W \ U).card = 2 := by
  intro W
  let S := H.filter (Bare G p)
  have hwW := hSub hw
  have hwH := (mem_sdiff.mp hwW).1
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hReverse : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hReverse⟩))
  have hS7 : S.card = 7 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW5 : W.card = 5 := by
    have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 5
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS7,hH]
  have hRest : (W \ U).card = 2 := by rw [card_sdiff_of_subset hSub,hW5,hU3]
  have hWsub : W.filter (Bare G w) ⊆ W \ U := by
    intro x hx
    obtain ⟨hxW,hwx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxW,fun hxU => hU hw hxU hwx.1.ne hwx.1⟩
  have hFilter : H.filter (Bare G w) = S.filter (Bare G w) ∪ W.filter (Bare G w) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hxH,hwx⟩
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS,hwx⟩
      · have hxp : x ≠ p := fun he => hNotP (he ▸ hwx)
        have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h =>
          (mem_insert.mp h).elim hxp hxS⟩
        exact Or.inr ⟨hxW,hwx⟩
    · rintro (⟨hxS,hwx⟩ | ⟨hxW,hwx⟩)
      · exact ⟨(mem_filter.mp hxS).1,hwx⟩
      · exact ⟨(mem_sdiff.mp hxW).1,hwx⟩
  have hDisj : Disjoint (S.filter (Bare G w)) (W.filter (Bare G w)) :=
    Finset.disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_insert_of_mem (mem_filter.mp hx).1)
  have hCount : (H.filter (Bare G w)).card = 5 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) w
    rw [hr] at h
    change bareContacts G H w = 5
    omega
  rw [hFilter,card_union_of_disjoint hDisj] at hCount
  change (S.filter (Bare G w)).card = 3 at hCol
  exact ⟨eq_of_subset_of_card_le hWsub (by omega),hRest⟩

#print axioms rank_eleven_zero_unique_four_exterior_ten_neighbors
end Erdos151.Order67
