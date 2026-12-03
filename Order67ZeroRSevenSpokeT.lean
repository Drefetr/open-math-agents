import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-!
# Centered ranks at a six-spoke ninth when seven-spoke highs are numerous

The arithmetic inputs combine the effective packing bound with the
spoke deficit and the shortage contributed by omitted seven-spoke highs.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- If width is at least eight and only four seven-spoke highs are
available, a deficit allowance of four spends one unit on each of four
six-spoke highs. -/
theorem exact_four_seven_spokes_of_width_eight {V : Type*} (S : Finset V) (c : V → ℕ)
    (hWidth : 8 ≤ S.card) (hSpokes : ∀ v ∈ S, c v ≤ 7)
    (hSeven : (S.filter fun v => c v = 7).card ≤ 4)
    (hCap : (∑ v ∈ S, (7 - c v)) ≤ 4) :
    S.card = 8 ∧ (S.filter fun v => c v = 7).card = 4 ∧
      (S.filter fun v => c v = 6).card = 4 ∧
      (∑ v ∈ S, (7 - c v)) = 4 := by
  let outside := S.filter fun v => c v < 7
  let seven := S.filter fun v => c v = 7
  let charge := fun v => if c v < 7 then (1 : ℕ) else 0
  have hPart : outside.card + seven.card = S.card := by
    have hFilter : S.filter (fun v => ¬ c v < 7) = seven := by
      ext v
      simp only [mem_filter, seven]
      exact and_congr_right fun hv => by have := hSpokes v hv; omega
    rw [← hFilter]
    exact card_filter_add_card_filter_not (s := S) (fun v => c v < 7)
  have hCount : (∑ v ∈ S, charge v) = outside.card := by
    simp [charge, outside, sum_boole]
  have hPoint (v : V) (_hv : v ∈ S) : charge v ≤ 7 - c v := by
    dsimp [charge]
    split <;> omega
  have hLower := sum_le_sum hPoint
  rw [hCount] at hLower
  change seven.card ≤ 4 at hSeven
  have hOutside : outside.card = 4 := by omega
  have hExact : (∑ v ∈ S, (7 - c v)) = 4 := by omega
  have hSix : S.filter (fun v => c v = 6) = outside := by
    ext v
    simp only [mem_filter, outside]
    refine and_congr_right fun hv => ⟨by omega, fun hSpoke => ?_⟩
    by_contra hNe
    have hStrict : charge v < 7 - c v := by simp [charge, hSpoke]; omega
    have hTotal := sum_lt_sum hPoint ⟨v, hv, hStrict⟩
    rw [hCount, hOutside, hExact] at hTotal
    exact (lt_irrefl _ hTotal)
  have hSevenExact : seven.card = 4 := by omega
  rw [hSix]
  exact ⟨by omega, hSevenExact, hOutside, hExact⟩

/-- At a centered ten with at least six seven-spoke highs, the five chosen
highs are four ninths and one seven-spoke high. At least three of the
ninths have six spokes, and all four do if there are seven seven-spoke highs. -/
theorem six_spoke_ninth_ten_profile {g ninths sixSpokeNinths sevenSpokes : ℕ}
    (hg : 6 ≤ g) (hNinths : 4 ≤ ninths) (hSize : ninths + sevenSpokes ≤ 5)
    (hTypes : sixSpokeNinths ≤ ninths)
    (hBudget : 5 + g + ninths ≤ 10 + 2 * sevenSpokes + sixSpokeNinths) :
    g ≤ 7 ∧ sevenSpokes = 1 ∧ ninths = 4 ∧ 3 ≤ sixSpokeNinths ∧
      (g = 7 → sixSpokeNinths = 4) := by
  omega

/-- A centered eleven with at least six seven-spoke highs is possible
only with six such highs, and chooses four of them with three six-spoke
ninths. -/
theorem six_spoke_ninth_eleven_profile {g ninths sixSpokeNinths sevenSpokes : ℕ}
    (hg : 6 ≤ g) (hNinths : 3 ≤ ninths) (hSize : ninths + sevenSpokes ≤ 7)
    (hTypes : sixSpokeNinths ≤ ninths)
    (hBudget : 7 + g + ninths ≤ 5 + 2 * sevenSpokes + sixSpokeNinths) :
    g = 6 ∧ sevenSpokes = 4 ∧ ninths = 3 ∧ sixSpokeNinths = 3 := by
  omega

/-- Four selected vertices cannot each send two bare edges to the
omitted part of a set of size at most seven, when only the center is
allowed three incoming edges and the other omitted vertices have cap two. -/
theorem four_selected_bare_crossing_contradiction {n : ℕ} {G : SimpleGraph (Fin n)}
    {T S : Finset (Fin n)} {center : Fin n}
    (hT : T.card ≤ 7) (hSub : S ⊆ T) (hFour : S.card = 4)
    (hCenter : center ∈ T \ S) (hSend : ∀ v ∈ S, 2 ≤ bareContacts G (T \ S) v)
    (hAtCenter : bareContacts G S center ≤ 3)
    (hAtOther : ∀ v ∈ T \ S, v ≠ center → bareContacts G S v ≤ 2) : False := by
  let O := T \ S
  have hCenterO : center ∈ O := hCenter
  have hOCard : O.card = T.card - S.card := card_sdiff_of_subset hSub
  have hOtherCard : (O.erase center).card ≤ 2 := by
    rw [card_erase_of_mem hCenterO]
    omega
  have hSendTotal : 8 ≤ ∑ v ∈ O, bareContacts G S v := by
    rw [sum_bareContacts_comm]
    calc
      8 = ∑ _ ∈ S, (2 : ℕ) := by simp [hFour]
      _ ≤ ∑ v ∈ S, bareContacts G O v := sum_le_sum hSend
  have hOtherTotal :
      (∑ v ∈ O.erase center, bareContacts G S v) ≤ 2 * (O.erase center).card := by
    rw [sum_bareContacts_comm]
    apply sum_bareContacts_le_twice_card
    intro v hv
    exact hAtOther v (mem_erase.mp hv).2 (mem_erase.mp hv).1
  have hSplit := sum_erase_add O (bareContacts G S) hCenterO
  omega

/-- The two required crossings per selected vertex follow from two
bare neighbors in its own type set and independence of the chosen set. -/
theorem four_selected_bare_crossing_contradiction_of_indep {n : ℕ}
    {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {center : Fin n}
    (hT : T.card ≤ 7) (hSub : S ⊆ T) (hFour : S.card = 4)
    (hCenter : center ∈ T \ S) (hIndependent : G.IsIndepSet S)
    (hNeighbors : ∀ v ∈ S, 2 ≤ bareContacts G T v)
    (hAtCenter : bareContacts G S center ≤ 3)
    (hAtOther : ∀ v ∈ T \ S, v ≠ center → bareContacts G S v ≤ 2) : False := by
  apply four_selected_bare_crossing_contradiction hT hSub hFour hCenter ?_ hAtCenter hAtOther
  intro v hv
  have hInternal : bareContacts G S v = 0 := by
    classical
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro w hw hBare
    exact hIndependent hv hw hBare.1.ne hBare.1
  have hPartition := bareContacts_partition (G := G) (I := T) (H := S) v
  rw [inter_eq_right.mpr hSub, hInternal, Nat.add_zero] at hPartition
  rw [hPartition]
  exact hNeighbors v hv


/-- In an exact width-eight maximum containing four seven-spoke highs
with no high bare neighbors, the four six-spoke highs must each send
all three possible high bare crossings.  The graph-to-arithmetic projection
must supply the crossing lower bound and the four pointwise upper bounds. -/
theorem four_zero_mark_crossing_saturation {a b c d crossings : Nat}
    (ha : a <= 3) (hb : b <= 3) (hc : c <= 3) (hd : d <= 3)
    (hCrossings : 12 <= crossings) (hProjection : crossings <= a + b + c + d) :
    a = 3 /\ b = 3 /\ c = 3 /\ d = 3 := by
  omega

/-- Arithmetic projection for a T-centered ten when all four seven-spoke
highs have grade seven and no high bare neighbors. `u` counts selected
marks, `ninths` selected grade-nine highs, and `deficit` and `shortage`
are the usual marked packing charges. The raw bound uses 40 as the grade
total of five grade-eight highs: ninths add at most one each, while each
selected grade-seven mark subtracts one. Omitted marks each contribute
exactly two shortage units; all nonmarks cost at least one deficit unit. -/
theorem four_zero_mark_centered_ten_impossible
    {u ninths deficit shortage : Nat}
    (hMarks : u <= 4) (hSize : u + ninths <= 5)
    (hRaw : 44 + u <= 40 + ninths)
    (hDeficit : 5 <= deficit + u)
    (hShortage : 2 * (4 - u) <= shortage)
    (hBudget : deficit + shortage <= 10) : False := by
  omega

/-- At a T-centered eleven, at least three of the four seven-spoke highs
are chosen. If all four are grade seven, the centered raw floor is
incompatible with the seven available high places. The grade ceiling is
56 + ninths - u, with u selected grade-seven marks. -/
theorem four_zero_mark_centered_eleven_impossible {u ninths : Nat}
    (hMarks : 3 <= u) (hSize : u + ninths <= 7)
    (hRaw : 59 + u <= 56 + ninths) : False := by
  omega

/-- More generally, in any centered eleven the raw grade floor and
seven high places permit at most one selected grade-seven mark when at
least three seven-spoke marks are selected. `gradeSeven` may be less
than the total number `marks` of selected seven-spoke highs. -/
theorem centered_eleven_grade_seven_bound {marks gradeSeven ninths : Nat}
    (hMarks : 3 <= marks)
    (hSize : marks + ninths <= 7)
    (hRaw : 59 + gradeSeven <= 56 + ninths) :
    gradeSeven <= 1 /\ marks <= 4 := by
  omega

end Erdos151.Order67
