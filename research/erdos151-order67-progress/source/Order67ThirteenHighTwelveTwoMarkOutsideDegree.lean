import Order67ThirteenHighTwelveAfterIsolationTenSixCrossing

/-! Outside highs have only five available high bare neighbors in a two-mark probe. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_outside_high_degree_le_five
    (hH : H.card = 13) {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hxJ : x ∉ e.J) (hWidth : e.width = 8)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) :
    let Y := (H \ e.J).erase x
    Y.card = 4 ∧ ∀ y ∈ Y, bareContacts G H y ≤ 5 := by
  intro Y
  have hxOut : x ∈ H \ e.J := mem_sdiff.mpr ⟨hxH,hxJ⟩
  have hOut : (H \ e.J).card = 5 := by
    have hh := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hh
    change (H \ e.J).card + e.width = H.card at hh
    omega
  have hY4 : Y.card = 4 := by
    change ((H \ e.J).erase x).card = 4
    rw [card_erase_of_mem hxOut,hOut]
  refine ⟨hY4,?_⟩
  intro y hy
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hyJ := (mem_sdiff.mp (mem_erase.mp hy).2).2
  have hyx := (mem_erase.mp hy).1
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨t,hbt,hat⟩ => h.2 ⟨t,hat,hbt⟩⟩
  have hyxBare : ¬ Bare G y x := by
    intro h
    have hyOld : y ∈ bareRow G x ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm h⟩,hyH⟩
    exact hyJ (hKeep hyOld)
  have hSub : H.filter (Bare G y) ⊆
      ((e.J ∩ H).filter (Bare G y)) ∪ (Y.erase y) := by
    intro z hz
    obtain ⟨hzH,hyz⟩ := mem_filter.mp hz
    by_cases hzJ : z ∈ e.J
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ,hzH⟩,hyz⟩)
    · have hzx : z ≠ x := fun he => hyxBare (he ▸ hyz)
      have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
      exact mem_union_right _ (mem_erase.mpr ⟨hyz.1.ne.symm,hzY⟩)
  have hh := (card_le_card hSub).trans (card_union_le _ _)
  rw [card_erase_of_mem hy,hY4] at hh
  change bareContacts G H y ≤ bareContacts G (e.J ∩ H) y + (4 - 1) at hh
  have hTwo := hCols y hy
  omega

#print axioms two_mark_outside_high_degree_le_five
end Erdos151.Order67.AfterIsolation
