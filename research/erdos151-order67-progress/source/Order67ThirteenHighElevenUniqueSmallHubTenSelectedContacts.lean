import Order67ThirteenHighElevenUniqueSmallHubTenSelectedProfile
/-! A selected exterior triple sends seven bare contacts into the deficient row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_exterior_grade_sum_contacts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hWind : G.IsIndepSet (H \ insert p (H.filter (Bare G p)) : Finset (Fin 67)))
    (hSum : 26 ≤ ∑ x ∈ H \ insert p (H.filter (Bare G p)), bareDegree G x) :
    let W := H \ insert p (H.filter (Bare G p))
    7 ≤ ∑ x ∈ W, bareContacts G H x := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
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
  have hEach : ∀ x ∈ W, 2 * bareDegree G x ≤ 15 + bareContacts G H x := by
    intro x hx
    have hxH := (mem_sdiff.mp hx).1
    have hCaps := rank_eleven_unique_small_hub_independent_exterior_grade_caps
      c hH hAlpha hpH hp11 hp2 hUnique hWind x hx
    have hSp := c.spokesCap x hxH
    have hn8 : spokes G H x ≠ 8 := by
      intro he
      have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
      omega
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change bareContacts G H x + spokes G H x = bareDegree G x at hcut
    by_cases hx9 : bareDegree G x = 9
    · have hn7 : spokes G H x ≠ 7 := by
        intro he
        have := hCaps.2 he
        omega
      omega
    · omega
  have hh := sum_le_sum hEach
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hW3] at hh
  change 26 ≤ ∑ x ∈ W, bareDegree G x at hSum
  change 7 ≤ ∑ x ∈ W, bareContacts G H x
  omega
#print axioms rank_eleven_unique_small_hub_exterior_grade_sum_contacts
end Erdos151.Order67
