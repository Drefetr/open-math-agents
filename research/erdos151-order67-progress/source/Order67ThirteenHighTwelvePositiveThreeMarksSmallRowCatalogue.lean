import Order67ThirteenHighTwelvePositiveThreeMarksMinimumSmallCaller

/-! An exhaustive bounded row catalogue for the actual three-mark root. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

def nineSmallRowCodes : List (Fin 512) :=
  (List.finRange 512).filter fun code => decide ((atlasMaskOfNat 9 code.val).card ≤ 3)

theorem nine_small_row_codes_length : nineSmallRowCodes.length = 130 := by
  decide +kernel

theorem nine_small_row_codes_cover (R : Finset (Fin 9)) (hR : R.card ≤ 3) :
    ∃ code ∈ nineSmallRowCodes, atlasMaskOfNat 9 code.val = R := by
  let code : Fin 512 := ⟨atlasFinsetCode R, by simpa using atlasFinsetCode_lt R⟩
  have hCode : atlasMaskOfNat 9 code.val = R := atlasMaskOfNat_finsetCode R
  refine ⟨code,?_,hCode⟩
  simp only [nineSmallRowCodes,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rw [hCode]
  exact hR

#print axioms nine_small_row_codes_length
#print axioms nine_small_row_codes_cover
end Erdos151.Order67.HighCut
