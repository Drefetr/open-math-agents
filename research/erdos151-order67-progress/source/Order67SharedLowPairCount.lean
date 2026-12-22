import Mathlib.Data.Finset.Powerset
import Order67BarePacking

/-! Counting common bare neighbors for unordered pairs of marked highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A witness with at most two bare contacts to `S` covers at most one pair
in `S`. The reserved lows cover no pair. -/
theorem choose_two_le_common_bare_witnesses {S C L U : Finset (Fin n)}
    (hHighCap : ∀ v ∈ C, bareContacts G S v ≤ 2)
    (hLowCap : ∀ v ∈ L, bareContacts G S v ≤ 2)
    (hReserveCap : ∀ v ∈ U, bareContacts G S v ≤ 1)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ v ∈ C ∪ L, Bare G v x ∧ Bare G v y) :
    S.card.choose 2 ≤ C.card + (L \ U).card := by
  classical
  let contacts (v : Fin n) := S.filter (Bare G v)
  let witnesses := C ∪ (L \ U)
  have hCover : S.powersetCard 2 ⊆ witnesses.image contacts := by
    intro pair hPairMem
    obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp hPairMem
    obtain ⟨x, y, hNe, hEq⟩ := card_eq_two.mp hCard
    have hx : x ∈ S := hSub (by simp [hEq])
    have hy : y ∈ S := hSub (by simp [hEq])
    obtain ⟨v, hv, hvx, hvy⟩ := hPair x hx y hy hNe
    have hContacts : pair ⊆ contacts v := by
      rw [hEq]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hx, hvx⟩
      · exact mem_filter.mpr ⟨hy, hvy⟩
    have hAtLeast : 2 ≤ bareContacts G S v := by
      simpa only [hCard, bareContacts, contacts] using card_le_card hContacts
    have hNotReserved : v ∉ U := fun h => by
      have := hReserveCap v h
      omega
    have hCap : bareContacts G S v ≤ 2 := by
      rcases mem_union.mp hv with hv | hv
      · exact hHighCap v hv
      · exact hLowCap v hv
    have hPairEq : pair = contacts v :=
      eq_of_subset_of_card_le hContacts (by simpa only [hCard, bareContacts, contacts] using hCap)
    have hWitness : v ∈ witnesses := by
      rcases mem_union.mp hv with hv | hv
      · exact mem_union.mpr (Or.inl hv)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hv, hNotReserved⟩))
    exact mem_image.mpr ⟨v, hWitness, hPairEq.symm⟩
  calc
    S.card.choose 2 = (S.powersetCard 2).card := (card_powersetCard 2 S).symm
    _ ≤ (witnesses.image contacts).card := card_le_card hCover
    _ ≤ witnesses.card := card_image_le
    _ ≤ C.card + (L \ U).card := card_union_le _ _

/-- The six marked highs of the four-`Z` case require more witness pairs
than the four possible high witnesses and the unreserved lows supply. -/
theorem six_marks_exceed_four_high_witnesses_after_reserving_forty_four_lows
    {S C L U : Finset (Fin n)}
    (hS : S.card = 6) (hC : C.card ≤ 4) (hL : L.card ≤ 53)
    (hU : U ⊆ L) (hUCard : 44 ≤ U.card)
    (hHighCap : ∀ v ∈ C, bareContacts G S v ≤ 2)
    (hLowCap : ∀ v ∈ L, bareContacts G S v ≤ 2)
    (hReserveCap : ∀ v ∈ U, bareContacts G S v ≤ 1)
    (hPair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ v ∈ C ∪ L, Bare G v x ∧ Bare G v y) : False := by
  have hBound := choose_two_le_common_bare_witnesses hHighCap hLowCap hReserveCap hPair
  rw [hS] at hBound
  change 15 ≤ C.card + (L \ U).card at hBound
  have hLows := card_sdiff_add_card_eq_card hU
  omega

end Erdos151.Order67
