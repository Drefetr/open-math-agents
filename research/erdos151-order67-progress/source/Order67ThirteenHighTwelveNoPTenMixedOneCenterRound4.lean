import Order67ThirteenHighTwelveNoPTenMixedSixShapeRound4
/-! A seven-high successor with six eight-spoke highs has one center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_twelve_no_p_ten_mixed_one_center_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hJ7 : (J ∩ H).card = 7)
    (hJ6 : (J ∩ (H.filter fun x => spokes G H x = 8)).card = 6) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    ∃ p ∈ X, p ∈ J ∧ J ∩ X = {p} := by
  intro U X
  have hDiff : (J ∩ H) \ U = J ∩ X := by
    ext x
    simp [X, and_assoc]
  have hInter : (J ∩ H) ∩ U = J ∩ U := by
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨hxJ,hxH⟩,hxU⟩
      exact ⟨hxJ,hxU⟩
    · rintro ⟨hxJ,hxU⟩
      exact ⟨⟨hxJ,(mem_filter.mp hxU).1⟩,hxU⟩
  have hh := card_sdiff_add_card_inter (J ∩ H) U
  rw [hDiff,hInter,hJ7] at hh
  change (J ∩ U).card = 6 at hJ6
  have hOne : (J ∩ X).card = 1 := by omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hOne
  have hpMem : p ∈ J ∩ X := hp.symm ▸ mem_singleton_self p
  exact ⟨p,(mem_inter.mp hpMem).2,(mem_inter.mp hpMem).1,hp⟩
#print axioms rank_twelve_no_p_ten_mixed_one_center_round4
end Erdos151.Order67
