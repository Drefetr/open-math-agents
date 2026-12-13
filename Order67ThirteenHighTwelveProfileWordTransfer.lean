import Order67ThirteenHighTwelveProfileWordRow
import Order67ThirteenHighTwelvePositiveProfileRow
import Order67ThirteenHighTwelvePositiveWordProof

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open scoped Classical

theorem raw_profile_word_of_row {p : Profile} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    (hRows : RowsFor (fun i => row p.rows i) F) {i : Fin 13} {b extra n ex : Nat} {S : Finset (Fin 13)}
    (h : ProfileRow F p.b i b extra S n ex) : rawProfileRow p (setWord S) i b extra n ex = true := by
  obtain ⟨hInd,hi,h9,h12,hSize,hw,hd,hg,hCost⟩ := h
  have hp (j : Fin 13) : pop13 (row p.rows j &&& setWord S) = contacts F S j :=
    (pop13_correct _).trans (bitCount_contacts hRows S j)
  have hD := (pop13_correct _).trans (bitCount_degree hRows i)
  have hW := (pop13_correct _).trans (bitCount_setWord S)
  have h0 := Bool.eq_false_iff.mpr (mt (setWord_test S i).mp hi)
  have hFloor : roof n=floorAt n := by interval_cases n <;> rfl
  have hE : probeExcess p (setWord S) = ∑ j ∈ univ \ S, (contacts F S j-2) := by
    rw [probeExcess,sumBelow_eq_fin]
    simp only [setWord_test,hp]
    rw [sum_ite]
    simp
    rw [show univ.filter (fun j => j ∉ S) = univ \ S by ext j; simp]
  have hB : probeScore p (setWord S) = ∑ j ∈ S, (p.b j-5) := by
    rw [probeScore,sumBelow_eq_fin]
    simp only [setWord_test]
    rw [sum_ite]
    simp [Profile.b]
  unfold rawProfileRow rawRowAt rawRowBudget
  dsimp only
  rw [h0,wordIndependent_of_set hRows hInd,decide_eq_true (And.intro h9 h12),hp,hD,hW,hFloor,hE,hB]
  simp only [Bool.not_false,Bool.true_and,decide_eq_true_eq]
  exact ⟨hSize,hw,hd,hg,hCost⟩

#print axioms raw_profile_word_of_row
end Erdos151.Order67.RankTwelveProfile
