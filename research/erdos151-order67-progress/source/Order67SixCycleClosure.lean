import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-! Finite counting and crossing lemmas for the six-cycle projection. -/

namespace Erdos151.Order67.SixCycle

open Finset
open scoped BigOperators

/-- The two roles coming from each zero-cycle discard cannot fit into one
two-cycle discard role per exceptional mark. -/
theorem no_doubled_discard_roles {A : Type*} [Fintype A]
    (assign : A × Bool → A) (hInjective : Function.Injective assign) : IsEmpty A := by
  refine ⟨fun a => ?_⟩
  have hCard := Fintype.card_le_of_injective assign hInjective
  have hPositive := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩)
  simp only [Fintype.card_prod, Fintype.card_bool] at hCard
  omega

/-- Four selected leaves hitting different groups force the partition of eight
leaves into groups of size at least two to consist of four pairs. -/
theorem mixed_groups_are_pairs {V : Type*} [DecidableEq V]
    (groups : Finset (Finset V)) (selected : Finset V)
    (hCover : selected ⊆ groups.biUnion id) (hSelected : selected.card = 4)
    (hTotal : ∑ group ∈ groups, group.card = 8)
    (hMin : ∀ group ∈ groups, 2 ≤ group.card)
    (hOne : ∀ group ∈ groups, (group ∩ selected).card ≤ 1) :
    ∀ group ∈ groups, group.card = 2 := by
  have hCoverInter : selected ⊆ groups.biUnion (fun group => group ∩ selected) := by
    intro v hv
    obtain ⟨group, hGroup, hMem⟩ := mem_biUnion.mp (hCover hv)
    exact mem_biUnion.mpr ⟨group, hGroup, mem_inter.mpr ⟨hMem, hv⟩⟩
  have hLower : 4 ≤ groups.card := by
    calc
      4 = selected.card := hSelected.symm
      _ ≤ (groups.biUnion (fun group => group ∩ selected)).card := card_le_card hCoverInter
      _ ≤ ∑ group ∈ groups, (group ∩ selected).card := card_biUnion_le
      _ ≤ ∑ _group ∈ groups, 1 := sum_le_sum hOne
      _ = groups.card := by simp
  intro group hGroup
  by_contra hNe
  have hStrict : (∑ _group ∈ groups, 2) < ∑ row ∈ groups, row.card :=
    sum_lt_sum hMin ⟨group, hGroup, by have := hMin group hGroup; omega⟩
  rw [hTotal] at hStrict
  simp at hStrict
  omega

/-- At a chosen leaf, the four matchings reach every vertex on the other side.
An additional selected cross pair missing the bare matching and the opposite
cycle pair's own matching belongs to one of the other two mixed matchings. -/
theorem other_mixed_matching {V : Type*} [DecidableEq V] (partner : Fin 4 → V → V)
    (side : Finset V) (hSide : side.card = 4) {x y : V} (own : Fin 4)
    (hCross : ∀ i, partner i x ∈ side)
    (hDistinct : Function.Injective (fun i => partner i x))
    (hY : y ∈ side) (hNotBare : partner 0 x ≠ y) (hNotOwn : partner own x ≠ y) :
    ∃ i, i ≠ 0 ∧ i ≠ own ∧ partner i x = y := by
  let image := (univ : Finset (Fin 4)).image (fun i => partner i x)
  have hInclusion : image ⊆ side := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hCross i
  have hImage : image.card = 4 := by
    simp [image, card_image_of_injective, hDistinct]
  have hEqual := eq_of_subset_of_card_le hInclusion (by rw [hSide, hImage])
  have hYImage : y ∈ image := hEqual.symm ▸ hY
  obtain ⟨i, _, hi⟩ := mem_image.mp hYImage
  exact ⟨i, fun h => hNotBare (h ▸ hi), fun h => hNotOwn (h ▸ hi), hi⟩

end Erdos151.Order67.SixCycle
