import Order67ThirteenHighElevenWordOriginal

/-! Instantiate a numerical certificate using only grades and bare edges on the actual labelled highs. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTwelveSupport (RowsFor setWord setWord_test encodeRow_lt)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem original_labelled_word_exclusion {G : SimpleGraph (Fin 67)} {c : Certificate}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) (hBound : c.nines < 8192) (hw : weightsOK c = true)
    (hd : distinctCosts c) (hCheck : ∀ s < 8192, lowMaskOK c s = true ∧ rowsCover c s = true)
    (hScore : 54*(c.cap : ℤ) < lowerScore c) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    (∀ i j : Fin 13, (row c.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) →
    (∀ i : Fin 13, c.nines.testBit i.val = true ↔ bareDegree G (e i) = 9) → False := by
  intro H hCap e hImage hEdges hNine
  let F : SimpleGraph (Fin 13) := {
    Adj := fun i j => Bare G (e i) (e j)
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun ⟨w,h₁,h₂⟩ => h.2 ⟨w,h₂,h₁⟩⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let Y := H.filter (fun z => bareDegree G z = 9)
  have hBits : c.nines = setWord (selectedLabels e Y) := by
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hl : n < 13
    · let i : Fin 13 := ⟨n,hl⟩
      change c.nines.testBit i.val = (setWord (selectedLabels e Y)).testBit i.val
      apply Bool.eq_iff_iff.mpr
      have hi : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
      simp only [hNine,setWord_test,selectedLabels,Y,mem_filter,mem_univ,true_and,hi]
    · have hPow : 2^13 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      have hB : c.nines < 2^n := hBound.trans_le hPow
      have hS : setWord (selectedLabels e Y) < 2^n := (encodeRow_lt _).trans_le hPow
      rw [Nat.testBit_lt_two_pow hB,Nat.testBit_lt_two_pow hS]
  exact original_strict_word_certificate_impossible (c := c) (F := F) hG hc hn ha hCap hImage
    (fun _ _ => Iff.rfl) hEdges hBits hw hd (fun s hs => (hCheck s hs).2) (fun m hm => (hCheck m hm).1) hScore

#print axioms original_labelled_word_exclusion
end Erdos151.Order67.RankElevenLowWord
