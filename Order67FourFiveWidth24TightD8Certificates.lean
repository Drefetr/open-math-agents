import Order67FourFiveWidth24TightD8Block0
import Order67FourFiveWidth24TightD8Block16
import Order67FourFiveWidth24TightD8Block32
import Order67FourFiveWidth24TightD8Block48
import Order67FourFiveWidth24TightD8Block64
import Order67FourFiveWidth24TightD8Block80
import Order67FourFiveWidth24TightD8Block96
import Order67FourFiveWidth24TightD8Block112
import Order67FourFiveWidth24TightD8Block128
import Order67FourFiveWidth24TightD8Block144
import Order67FourFiveWidth24TightD8Block160
import Order67FourFiveWidth24TightD8Block176
import Order67FourFiveWidth24TightD8Block192
import Order67FourFiveWidth24TightD8Block208
import Order67FourFiveWidth24TightD8Block224
import Order67FourFiveWidth24TightD8Block240
import Order67FourFiveWidth24TightD8Block256
import Order67FourFiveWidth24TightD8Block272
import Order67FourFiveWidth24TightD8Block288
import Order67FourFiveWidth24TightD8Block304
import Order67FourFiveWidth24TightD8Block320
import Order67FourFiveWidth24TightD8Block336
import Order67FourFiveWidth24TightD8Block352
import Order67FourFiveWidth24TightD8Block368
import Order67FourFiveWidth24TightD8Block384
import Order67FourFiveWidth24TightD8Block400

namespace Erdos151.Order67

theorem four_five_width24_obstruction_degree8 (i : Fin 410) :
    let neighbors := atlasLevel8Rows[i.val]?.getD #[]
    (i.val = 214 ∨ i.val = 215) ∨ ∃ o, fourFiveWidthObstructionCheck 15 8 (fourFiveRootWidthBudget 8 50 102 neighbors) neighbors o = true := by
  by_cases h214 : i.val = 214
  · exact Or.inl (by simp [h214])
  by_cases h215 : i.val = 215
  · exact Or.inl (by simp [h215])
  by_cases h16 : i.val < 16
  · have hUpper := h16
    let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_0 j
    refine Or.inr ⟨width24Obstructions_8_0[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h32 : i.val < 32
  · have hUpper := h32
    have hLower : 16 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_16 j
    refine Or.inr ⟨width24Obstructions_8_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h48 : i.val < 48
  · have hUpper := h48
    have hLower : 32 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 32, by omega⟩
    have hj : 32 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_32 j
    refine Or.inr ⟨width24Obstructions_8_32[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h64 : i.val < 64
  · have hUpper := h64
    have hLower : 48 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 48, by omega⟩
    have hj : 48 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_48 j
    refine Or.inr ⟨width24Obstructions_8_48[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h80 : i.val < 80
  · have hUpper := h80
    have hLower : 64 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 64, by omega⟩
    have hj : 64 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_64 j
    refine Or.inr ⟨width24Obstructions_8_64[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h96 : i.val < 96
  · have hUpper := h96
    have hLower : 80 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 80, by omega⟩
    have hj : 80 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_80 j
    refine Or.inr ⟨width24Obstructions_8_80[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h112 : i.val < 112
  · have hUpper := h112
    have hLower : 96 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 96, by omega⟩
    have hj : 96 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_96 j
    refine Or.inr ⟨width24Obstructions_8_96[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h128 : i.val < 128
  · have hUpper := h128
    have hLower : 112 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 112, by omega⟩
    have hj : 112 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_112 j
    refine Or.inr ⟨width24Obstructions_8_112[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h144 : i.val < 144
  · have hUpper := h144
    have hLower : 128 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 128, by omega⟩
    have hj : 128 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_128 j
    refine Or.inr ⟨width24Obstructions_8_128[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h160 : i.val < 160
  · have hUpper := h160
    have hLower : 144 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 144, by omega⟩
    have hj : 144 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_144 j
    refine Or.inr ⟨width24Obstructions_8_144[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h176 : i.val < 176
  · have hUpper := h176
    have hLower : 160 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 160, by omega⟩
    have hj : 160 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_160 j
    refine Or.inr ⟨width24Obstructions_8_160[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h192 : i.val < 192
  · have hUpper := h192
    have hLower : 176 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 176, by omega⟩
    have hj : 176 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_176 j
    refine Or.inr ⟨width24Obstructions_8_176[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h208 : i.val < 208
  · have hUpper := h208
    have hLower : 192 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 192, by omega⟩
    have hj : 192 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_192 j
    refine Or.inr ⟨width24Obstructions_8_192[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h224 : i.val < 224
  · have hUpper := h224
    have hLower : 208 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 208, by omega⟩
    have hj : 208 + j.val = i.val := by dsimp [j]; omega
    have hGood214 : j.val ≠ 6 := by
      intro heq; apply h214; rw [← hj]; omega
    have hGood215 : j.val ≠ 7 := by
      intro heq; apply h215; rw [← hj]; omega
    have hCheck := four_five_width24_checked_8_208 j hGood214 hGood215
    refine Or.inr ⟨width24Obstructions_8_208[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h240 : i.val < 240
  · have hUpper := h240
    have hLower : 224 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 224, by omega⟩
    have hj : 224 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_224 j
    refine Or.inr ⟨width24Obstructions_8_224[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h256 : i.val < 256
  · have hUpper := h256
    have hLower : 240 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 240, by omega⟩
    have hj : 240 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_240 j
    refine Or.inr ⟨width24Obstructions_8_240[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h272 : i.val < 272
  · have hUpper := h272
    have hLower : 256 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 256, by omega⟩
    have hj : 256 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_256 j
    refine Or.inr ⟨width24Obstructions_8_256[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h288 : i.val < 288
  · have hUpper := h288
    have hLower : 272 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 272, by omega⟩
    have hj : 272 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_272 j
    refine Or.inr ⟨width24Obstructions_8_272[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h304 : i.val < 304
  · have hUpper := h304
    have hLower : 288 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 288, by omega⟩
    have hj : 288 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_288 j
    refine Or.inr ⟨width24Obstructions_8_288[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h320 : i.val < 320
  · have hUpper := h320
    have hLower : 304 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 304, by omega⟩
    have hj : 304 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_304 j
    refine Or.inr ⟨width24Obstructions_8_304[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h336 : i.val < 336
  · have hUpper := h336
    have hLower : 320 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 320, by omega⟩
    have hj : 320 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_320 j
    refine Or.inr ⟨width24Obstructions_8_320[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h352 : i.val < 352
  · have hUpper := h352
    have hLower : 336 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 336, by omega⟩
    have hj : 336 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_336 j
    refine Or.inr ⟨width24Obstructions_8_336[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h368 : i.val < 368
  · have hUpper := h368
    have hLower : 352 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 352, by omega⟩
    have hj : 352 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_352 j
    refine Or.inr ⟨width24Obstructions_8_352[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h384 : i.val < 384
  · have hUpper := h384
    have hLower : 368 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 368, by omega⟩
    have hj : 368 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_368 j
    refine Or.inr ⟨width24Obstructions_8_368[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  by_cases h400 : i.val < 400
  · have hUpper := h400
    have hLower : 384 ≤ i.val := by omega
    let j : Fin 16 := ⟨i.val - 384, by omega⟩
    have hj : 384 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_384 j
    refine Or.inr ⟨width24Obstructions_8_384[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck
  · have hUpper := i.isLt
    have hLower : 400 ≤ i.val := by omega
    let j : Fin 10 := ⟨i.val - 400, by omega⟩
    have hj : 400 + j.val = i.val := by dsimp [j]; omega
    have hCheck := four_five_width24_checked_8_400 j
    refine Or.inr ⟨width24Obstructions_8_400[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using hCheck

end Erdos151.Order67
