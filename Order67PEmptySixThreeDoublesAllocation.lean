import Order67PEmptySixDoubleDiscarded

/-! Four kept leaves exhaust the capacity of the two other discarded spokes. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem six_three_double_discarded_allocation
    {G : SimpleGraph (Fin 67)} {D F R : Finset (Fin 67)}
    (hD : D.card = 3) (hF : F.card = 4) (hDis : Disjoint F R)
    (hNeed : ∀ x ∈ F ∪ R, 1 ≤ bareContacts G D x)
    (hCap : ∀ y ∈ D, bareContacts G (F ∪ R) y ≤ 2)
    {y : Fin 67} (hy : y ∈ D) (hy0 : bareContacts G F y = 0) :
    (∀ z ∈ D, bareContacts G F z = 0 → z = y) ∧ ∀ x ∈ R, Bare G x y := by
  let E := D.erase y
  have hE2 : E.card = 2 := by
    change (D.erase y).card = 2
    rw [card_erase_of_mem hy,hD]
  have hCapF (z : Fin 67) (hz : z ∈ D) : bareContacts G F z ≤ 2 := by
    exact (card_le_card (filter_subset_filter _ (subset_union_left : F ⊆ F ∪ R))).trans (hCap z hz)
  have hLower := sum_le_sum (s := F) fun x hx => hNeed x (mem_union_left _ hx)
  rw [sum_const,smul_eq_mul,mul_one,hF,sum_bareContacts_comm F D] at hLower
  have hh := sum_erase_add D (fun z => bareContacts G F z) hy
  change (∑ z ∈ E, bareContacts G F z) + bareContacts G F y = _ at hh
  have hFull (z : Fin 67) (hz : z ∈ E) : bareContacts G F z = 2 := by
    have hOthers := sum_le_sum (s := E.erase z) fun w hw => hCapF w (mem_of_mem_erase (mem_of_mem_erase hw))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz,hE2] at hOthers
    have hPart := sum_erase_add E (fun w => bareContacts G F w) hz
    have hUp := hCapF z (mem_of_mem_erase hz)
    omega
  refine ⟨?_,?_⟩
  · intro z hz hz0
    by_contra hne
    have h2 := hFull z (mem_erase.mpr ⟨hne,hz⟩)
    omega
  · intro x hx
    obtain ⟨z,hz⟩ := card_pos.mp (hNeed x (mem_union_right _ hx))
    obtain ⟨hzD,hxz⟩ := mem_filter.mp hz
    suffices z = y from this ▸ hxz
    by_contra hne
    have hz2 := hFull z (mem_erase.mpr ⟨hne,hzD⟩)
    have hX : x ∉ F.filter (Bare G z) := fun h => (Finset.disjoint_left.mp hDis (mem_filter.mp h).1 hx)
    have hxz' : Bare G z x := ⟨hxz.1.symm,fun ⟨w,hzw,hxw⟩ => hxz.2 ⟨w,hxw,hzw⟩⟩
    have hSub : insert x (F.filter (Bare G z)) ⊆ (F ∪ R).filter (Bare G z) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨mem_union_right _ hx,hxz'⟩
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
    have hLe := card_le_card hSub
    rw [card_insert_of_notMem hX] at hLe
    change bareContacts G F z + 1 ≤ bareContacts G (F ∪ R) z at hLe
    have hc := hCap z hzD
    omega

#print axioms six_three_double_discarded_allocation
end Erdos151.Order67.ThirteenHighThirteen