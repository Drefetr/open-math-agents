import Order67ThirteenHighTwelveNoPSixZeroDoubleCenters

/-! An omitted inactive high is bare to both companions of a double center. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_double_companion_cross
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1)
    {p : Fin 67} (hp : p ∈ H) (hp8 : spokes G H p ≠ 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let D := X.filter fun y => bareContacts G U y = 0
    bareContacts G U p = 2 →
    (J ∩ D).card = 2 → J ∩ X = insert p (J ∩ D) →
    (∀ x ∈ X, x ∉ J → 2 ≤ bareContacts G (J ∩ H) x) →
    ∀ x ∈ D, x ∉ J → (J ∩ H).filter (Bare G x) = J ∩ D := by
  intro U X D hp2 hR2 hSel hQuota x hx hxJ
  have hpRow := (rank_twelve_no_p_six_zero_double_leaf_center ctx hH hAlpha hP hCount hNoException hp hp8 hp2).2.2
  obtain ⟨hxX,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
  have hNoU : U.filter (Bare G x) = ∅ := card_eq_zero.mp hx0
  have hNoP : ¬ Bare G x p := by
    intro h
    have hh : x ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hxH,
      ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩⟩
    rw [hpRow] at hh
    exact hxU (mem_filter.mp hh).1
  have hSub : (J ∩ H).filter (Bare G x) ⊆ J ∩ D := by
    intro y hy
    obtain ⟨⟨hyJ,hyH⟩,hxy⟩ := (mem_filter.mp hy).imp_left mem_inter.mp
    have hyU : y ∉ U := fun h => by
      have hh : y ∈ U.filter (Bare G x) := mem_filter.mpr ⟨h,hxy⟩
      simp [hNoU] at hh
    have hyX : y ∈ J ∩ X := mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
    rw [hSel] at hyX
    rcases mem_insert.mp hyX with rfl | hyD
    · exact (hNoP hxy).elim
    · exact hyD
  exact eq_of_subset_of_card_le hSub (hR2.symm ▸ hQuota x hxX hxJ)

#print axioms rank_twelve_no_p_six_zero_double_companion_cross
end Erdos151.Order67