import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-! Finite support and arrow counts for the four-row obstruction. -/

namespace Erdos151.Order67.FourSupport

open Finset

/-- A high label is the bit mask of the rows that choose it. The single block
flip exchanges the triple/single pair and the corresponding double pair. -/
def singleFlipSupport (row target : Fin 4) : Finset (Fin 16) :=
  univ.filter fun label =>
    let s := 2 ^ target.val
    let d := 2 ^ row.val + s
    label.val ≠ 0 ∧ label.val ≠ 15 ∧
      if label.val = s ∨ label.val = 15 - s ∨ label.val = d ∨ label.val = 15 - d then
        label.val.testBit row.val = false
      else label.val.testBit row.val = true

def tripleLabel (row : Fin 4) : Fin 16 :=
  ⟨15 - 2 ^ row.val, lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩

/-- Two distinct triple rows flipping toward the same target still choose
each other's marks and now share five chosen highs. -/
theorem same_target_overlap : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    tripleLabel j ∈ singleFlipSupport i k ∧
    tripleLabel i ∈ singleFlipSupport j k ∧
    (singleFlipSupport i k ∩ singleFlipSupport j k).card = 5 := by
  decide

/-- One outgoing flip per row cannot cover all six unordered row pairs. -/
theorem no_four_flip_cover (flip : Fin 4 → Fin 4)
    (hCover : ∀ i j, i ≠ j → flip i = j ∨ flip j = i) : False := by
  classical
  let rows : Finset (Fin 4) := univ
  let pairs : Finset (Finset (Fin 4)) := rows.image fun i => {i, flip i}
  have hBound : pairs.card ≤ 4 := card_image_le.trans (by simp [rows])
  have hSubset : rows.powersetCard 2 ⊆ pairs := by
    intro pair hPair
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hPair).2
    rcases hCover i j hij with h | h
    · exact mem_image.mpr ⟨i, mem_univ _, by simp [h]⟩
    · exact mem_image.mpr ⟨j, mem_univ _, by simpa [h] using (pair_comm j i)⟩
  have hAll := card_le_card hSubset
  have hSix : (rows.powersetCard 2).card = 6 := by
    rw [card_powersetCard]
    decide
  omega

end Erdos151.Order67.FourSupport
