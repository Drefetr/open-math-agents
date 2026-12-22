import Order67LabelledGlobalRaw
import Order67LabelledRawScreen
import Order67ZeroMarkGlobalRank

/-! The raw-budget refinement of the eight topology-250 representatives. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The high adjacency masks in the representative order of the coverage pilot. -/
def group250Mask (k : Fin 8) (i : Fin 14) : Nat :=
  let data := #[
    #[8192, 8320, 8448, 8704, 9216, 896, 7168, 7202, 7204, 7208, 976, 960, 960, 31],
    #[8192, 8320, 8448, 8704, 11264, 896, 7168, 7202, 7204, 7208, 976, 976, 960, 31],
    #[8192, 8320, 8448, 8704, 15360, 896, 7168, 7202, 7204, 7208, 976, 976, 976, 31],
    #[8192, 8320, 8448, 9216, 10240, 896, 7168, 7202, 7204, 7200, 968, 976, 960, 31],
    #[8192, 8320, 8448, 9216, 14336, 896, 7168, 7202, 7204, 7200, 968, 976, 976, 31],
    #[8192, 8320, 8960, 9216, 14336, 896, 7168, 7202, 7204, 7204, 968, 976, 976, 31],
    #[8320, 8448, 8704, 9216, 10240, 896, 7168, 7201, 7202, 7204, 968, 976, 960, 31],
    #[8320, 8448, 8704, 9216, 14336, 896, 7168, 7201, 7202, 7204, 968, 976, 976, 31]]
  let row := data[k.val]!
  row[i.val]!

def group250Upper (k : Fin 8) : DegreeSixLabel where
  mask := group250Mask k
  spokes i := zeroMarkDegreeFiveSpokeCap
    ((univ : Finset (Fin 14)).filter fun j => (group250Mask k i).testBit j.val).card

def group250Reduced (k : Fin 8) : DegreeSixLabel where
  mask := group250Mask k
  spokes i := if i = 6 ∨ (6 ≤ k.val ∧ i = 5) then 5 else (group250Upper k).spokes i

/-- Each geometry needs one or two local checks and the final XII check. -/
structure Group250RawChecks (k : Fin 8) : Prop where
  cutSix : labelledGradeNineRawCheck (group250Upper k) 6 = true
  cutFive : 6 ≤ k.val → labelledGradeNineRawCheck (group250Upper k) 5 = true
  global : labelledGlobalRawCheck (group250Reduced k) = true

private theorem group250_degree_three : ∀ k : Fin 8,
    ((group250Upper k).neighbors 5).card = 3 ∧ ((group250Upper k).neighbors 6).card = 3 := by
  decide +kernel

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- Removing the grade-nine value at the checked width-three sources
contradicts the raw budget of an actual XII. -/
theorem group250_raw_excluded_of_checks {k : Fin 8} {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L) (hMask : L.mask = group250Mask k)
    (hSpokeCap : ∀ i, L.spokes i ≤ zeroMarkDegreeFiveSpokeCap (L.neighbors i).card)
    {K : Finset (Fin n)} (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (hChecks : Group250RawChecks k) : False := by
  have hAdj : (group250Upper k).neighbors = L.neighbors := by
    funext i
    unfold DegreeSixLabel.neighbors
    apply filter_congr
    intro j _
    change (group250Mask k i).testBit j.val = true ↔ (L.mask i).testBit j.val = true
    rw [hMask]
  have hUpper (i : Fin 14) : L.spokes i ≤ (group250Upper k).spokes i := by
    change L.spokes i ≤ zeroMarkDegreeFiveSpokeCap ((group250Upper k).neighbors i).card
    rw [hAdj]
    exact hSpokeCap i
  have hEight (i : Fin 14) : L.spokes i ≤ 8 := by
    have hCap := hUpper i
    change L.spokes i ≤ zeroMarkDegreeFiveSpokeCap ((group250Upper k).neighbors i).card at hCap
    unfold zeroMarkDegreeFiveSpokeCap at hCap
    split at hCap <;> (try split at hCap) <;> omega
  have hGrade (i : Fin 14) : L.grade i ≤ (group250Upper k).grade i := by
    unfold DegreeSixLabel.grade
    rw [hAdj]
    exact Nat.add_le_add_left (hUpper i) _
  have hRefine (i : Fin 14) (hWidth : ((group250Upper k).neighbors i).card = 3)
      (hCheck : labelledGradeNineRawCheck (group250Upper k) i = true) : L.spokes i ≤ 5 := by
    have hNoNine := labelledGradeNineRawCheck_no_center h hAdj hGrade hEight hCheck
    have hWidthL : (L.neighbors i).card = 3 := hAdj ▸ hWidth
    have hActual : L.grade i = 3 + L.spokes i := by simp only [DegreeSixLabel.grade, hWidthL]
    have hSix := hSpokeCap i
    rw [hWidthL] at hSix
    change L.spokes i ≤ 6 at hSix
    omega
  have hReduced (i : Fin 14) : L.spokes i ≤ (group250Reduced k).spokes i := by
    by_cases hCut : i = 6 ∨ (6 ≤ k.val ∧ i = 5)
    · simp only [group250Reduced, hCut, if_true]
      rcases hCut with rfl | ⟨hk, rfl⟩
      · exact hRefine 6 (group250_degree_three k).2 hChecks.cutSix
      · exact hRefine 5 (group250_degree_three k).1 (hChecks.cutFive hk)
    · simpa only [group250Reduced, hCut, if_false] using hUpper i
  have hAdjReduced : (group250Reduced k).neighbors = L.neighbors := hAdj
  have hGradeReduced (i : Fin 14) : L.grade i ≤ (group250Reduced k).grade i := by
    unfold DegreeSixLabel.grade
    rw [hAdjReduced]
    exact Nat.add_le_add_left (hReduced i) _
  obtain ⟨hIndependent, hWidth, hRaw⟩ :=
    degreeSix_global_cap_raw_budget h hInd hLocal hSize (group250Reduced k).grade hGradeReduced
  exact labelledGlobalRawCheck_sound hChecks.global
    (by simpa only [hAdjReduced] using hIndependent) hWidth (by simpa only [hAdjReduced] using hRaw)

end Erdos151.Order67
