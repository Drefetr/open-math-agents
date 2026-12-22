import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
# Centered ranks with neither `(9,7)` nor `(9,6)` highs

These lemmas concern a terminal reached from a low eight formed by a
private-pair swap at a seven-spoke center. The number of all seven-spoke
highs is `g`. The chosen width is `t`, the number of chosen highs with
fewer than seven spokes is `outside`, and `retained` counts old low spokes.
-/

namespace Erdos151.Order67.ZeroRNineSix

open Finset

/-- The ten has three grade-nine choices. When at least six seven-spoke
highs exist, the fourth high must be a seven-spoke high. The raw grade
sum leaves no excess beyond that forced by the retained old lows. -/
theorem centered_ten_rank {g t outside ninths retained lowDeficit shortage raw extra : ℕ}
    (hg : 5 ≤ g) (hWidth : t ≤ 4) (hRetained : 4 ≤ retained)
    (hOutside : outside ≤ t) (hNinths : ninths ≤ outside)
    (hRaw : 61 + retained + extra ≤ raw) (hCeiling : raw ≤ 50 + 3 * t + ninths)
    (hDeficit : outside + ninths ≤ lowDeficit) (hShortage : g + outside ≤ t + shortage + 1)
    (hBudget : retained + lowDeficit + shortage ≤ 15) :
    t = 4 ∧ retained = 4 ∧ ninths = 3 ∧ raw = 65 ∧ extra = 0 ∧
      (6 ≤ g → outside = 3 ∧ lowDeficit ≤ 7) ∧
      (7 ≤ g → lowDeficit = 6 ∧ shortage = 5) ∧
      (outside = 4 → g = 5 ∧ lowDeficit = 7 ∧ shortage = 4) := by
  omega

/-- The eleven has two grade-nine choices. The cap allows a third
outside choice only when there are five seven-spoke highs. -/
theorem centered_eleven_rank {g t outside ninths retained lowDeficit shortage raw extra : ℕ}
    (hg : 5 ≤ g) (hWidth : t ≤ 6) (hRetained : 3 ≤ retained)
    (hOutside : outside ≤ t) (hNinths : ninths ≤ outside)
    (hRaw : 72 + retained + extra ≤ raw) (hCeiling : raw ≤ 55 + 3 * t + ninths)
    (hDeficit : outside + ninths ≤ lowDeficit) (hShortage : g + outside ≤ t + shortage + 1)
    (hBudget : retained + lowDeficit + shortage ≤ 9) :
    t = 6 ∧ retained = 3 ∧ ninths = 2 ∧ raw = 75 ∧ extra = 0 ∧ outside ≤ 3 ∧
      (6 ≤ g → outside = 2 ∧ lowDeficit ≤ 5) ∧
      (7 ≤ g → lowDeficit = 4 ∧ shortage = 2) ∧
      (outside = 3 → g = 5 ∧ lowDeficit = 5 ∧ shortage = 1) := by
  omega

/-- The twelve is impossible with at most six seven-spoke highs. With
seven, it chooses all six other seven-spoke highs and two outside highs,
and all chosen highs have grade eight. -/
theorem centered_twelve_rank {g t outside ninths retained lowDeficit shortage raw extra : ℕ}
    (hg : g ≤ 7) (hWidth : t ≤ 8) (hRetained : 2 ≤ retained)
    (hNinths : ninths ≤ outside) (hOtherSpokes : t + 1 ≤ g + outside)
    (hRaw : 82 + retained + extra ≤ raw) (hCeiling : raw ≤ 60 + 3 * t + ninths)
    (hDeficit : outside + ninths ≤ lowDeficit)
    (hBudget : retained + lowDeficit + shortage ≤ 4) :
    g = 7 ∧ t = 8 ∧ outside = 2 ∧ ninths = 0 ∧ retained = 2 ∧
      lowDeficit = 2 ∧ shortage = 0 ∧ raw = 84 ∧ extra = 0 := by
  omega

/-- One deficit unit for a spoke count below seven, with one more
unit for grade nine when grade-nine highs have at most five spokes. -/
private def spokeDeficitFloor (b c : ℕ) : ℕ :=
  (if c < 7 then 1 else 0) + (if b = 9 then 1 else 0)

private theorem spokeDeficit_eq {b c : ℕ} (hNine : b = 9 → c ≤ 5) :
    (if b = 9 then 5 - c else 6 - c) + spokeDeficitFloor b c = 7 - c := by
  by_cases hGrade : b = 9
  · have hSpokes := hNine hGrade
    have hOutside : c < 7 := by omega
    simp [spokeDeficitFloor, hGrade, hOutside]
    omega
  · by_cases hOutside : c < 7
    · simp [spokeDeficitFloor, hGrade, hOutside]
      omega
    · simp [spokeDeficitFloor, hGrade, hOutside]
      omega

private theorem spokeDeficitFloor_le {b c : ℕ} (hNine : b = 9 → c ≤ 5) :
    spokeDeficitFloor b c ≤ 7 - c := by
  have hExact := spokeDeficit_eq hNine
  omega

private theorem sum_spokeDeficitFloor {V : Type*} (H : Finset V) (b c : V → ℕ) :
    (∑ v ∈ H, spokeDeficitFloor (b v) (c v)) =
      (H.filter fun v => c v < 7).card + (H.filter fun v => b v = 9).card := by
  simp [spokeDeficitFloor, sum_add_distrib, sum_boole]

/-- After the compulsory payments for outside choices and ninths, the
remaining deficit counts the spokes below five at each ninth and the
spokes below six at each other high. -/
theorem chosen_low_deficit_accounting {V : Type*} (H : Finset V) (b c : V → ℕ)
    (hNine : ∀ v ∈ H, b v = 9 → c v ≤ 5) :
    (∑ v ∈ H, if b v = 9 then 5 - c v else 6 - c v) +
      ((H.filter fun v => c v < 7).card + (H.filter fun v => b v = 9).card) =
      ∑ v ∈ H, (7 - c v) := by
  rw [← sum_spokeDeficitFloor H b c, ← sum_add_distrib]
  exact sum_congr rfl fun v hv => spokeDeficit_eq (hNine v hv)

/-- The total deficit beyond five spokes among ninths fits in the slack
after paying for outside choices and ninths. In particular, one slack
unit allows at most one four-spoke ninth. -/
theorem ninth_spoke_shortfall_le_deficit_slack {V : Type*} (H : Finset V) (b c : V → ℕ)
    (hNine : ∀ v ∈ H, b v = 9 → c v ≤ 5) :
    (∑ v ∈ H with b v = 9, (5 - c v)) +
      ((H.filter fun v => c v < 7).card + (H.filter fun v => b v = 9).card) ≤
      ∑ v ∈ H, (7 - c v) := by
  rw [← chosen_low_deficit_accounting H b c hNine]
  refine add_le_add ?_ (le_refl _)
  rw [sum_filter]
  apply sum_le_sum
  intro v _
  by_cases he : b v = 9 <;> simp [he]

/-- The outside count and grade-nine count each contribute to the total
low-spoke deficit. -/
theorem outside_add_ninths_le_low_deficit {V : Type*} (H : Finset V) (b c : V → ℕ)
    (hNine : ∀ v ∈ H, b v = 9 → c v ≤ 5) :
    (H.filter fun v => c v < 7).card + (H.filter fun v => b v = 9).card ≤
      ∑ v ∈ H, (7 - c v) := by
  rw [← sum_spokeDeficitFloor H b c]
  exact sum_le_sum fun v hv => spokeDeficitFloor_le (hNine v hv)

/-- Equality of the low-spoke deficit with its count bound gives five
spokes at each ninth and six at each other outside choice. -/
theorem chosen_spokes_of_exact_low_deficit {V : Type*} (H : Finset V) (b c : V → ℕ)
    (hSpokes : ∀ v ∈ H, c v ≤ 7) (hNine : ∀ v ∈ H, b v = 9 → c v ≤ 5)
    (hExact : (∑ v ∈ H, (7 - c v)) =
      (H.filter fun v => c v < 7).card + (H.filter fun v => b v = 9).card) :
    ∀ v ∈ H, c v = if b v = 9 then 5 else if c v < 7 then 6 else 7 := by
  intro v hv
  have hPoint (x : V) (hx : x ∈ H) : spokeDeficitFloor (b x) (c x) ≤ 7 - c x :=
    spokeDeficitFloor_le (hNine x hx)
  have hEq : 7 - c v = spokeDeficitFloor (b v) (c v) := by
    by_contra hNe
    have hStrict := sum_lt_sum hPoint ⟨v, hv, lt_of_le_of_ne (hPoint v hv) (Ne.symm hNe)⟩
    rw [sum_spokeDeficitFloor, hExact] at hStrict
    exact (lt_irrefl _ hStrict)
  by_cases hb : b v = 9
  · have hc := hNine v hv hb
    have hOutside : c v < 7 := by omega
    simp [spokeDeficitFloor, hb, hOutside] at hEq ⊢
    omega
  · have hc := hSpokes v hv
    by_cases hOutside : c v < 7 <;>
      simp [spokeDeficitFloor, hb, hOutside] at hEq ⊢ <;> omega

private def highGradeCap (b : ℕ) : ℕ :=
  8 + if b = 9 then 1 else 0

private theorem le_highGradeCap {b : ℕ} (hb : b ≤ 9) : b ≤ highGradeCap b := by
  by_cases he : b = 9
  · simp [highGradeCap, he]
  · simp [highGradeCap, he]
    omega

private theorem sum_highGradeCap {V : Type*} (H : Finset V) (b : V → ℕ) :
    (∑ v ∈ H, highGradeCap (b v)) = 8 * H.card + (H.filter fun v => b v = 9).card := by
  simp [highGradeCap, sum_add_distrib, sum_boole, Nat.mul_comm]

/-- The raw ceiling sums the low cap five and the high cap eight,
plus one for every ninth. -/
theorem chosen_raw_sum_le_grade_ceiling {V : Type*} (H L : Finset V) (b : V → ℕ)
    (hHigh : ∀ v ∈ H, b v ≤ 9) (hLow : ∀ v ∈ L, b v ≤ 5) :
    (∑ v ∈ H, b v) + (∑ v ∈ L, b v) ≤
      8 * H.card + (H.filter fun v => b v = 9).card + 5 * L.card := by
  rw [← sum_highGradeCap H b]
  have hLowCap : (∑ _ ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  rw [← hLowCap]
  exact add_le_add (sum_le_sum fun v hv => le_highGradeCap (hHigh v hv)) (sum_le_sum hLow)

/-- Equality in the raw ceiling saturates the pointwise grade caps. -/
theorem chosen_grades_of_exact_raw_sum {V : Type*} (H L : Finset V) (b : V → ℕ)
    (hHigh : ∀ v ∈ H, b v ≤ 9) (hLow : ∀ v ∈ L, b v ≤ 5)
    (hExact : (∑ v ∈ H, b v) + (∑ v ∈ L, b v) =
      8 * H.card + (H.filter fun v => b v = 9).card + 5 * L.card) :
    (∀ v ∈ H, b v = if b v = 9 then 9 else 8) ∧ (∀ v ∈ L, b v = 5) := by
  have hPoint (v : V) (hv : v ∈ H) : b v ≤ highGradeCap (b v) :=
    le_highGradeCap (hHigh v hv)
  have hHighSum := sum_le_sum hPoint
  have hLowSum := sum_le_sum hLow
  have hCapSum := sum_highGradeCap H b
  have hCapLow : (∑ _ ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hEq : b v = highGradeCap (b v) := by
      by_contra hNe
      have hStrict := sum_lt_sum hPoint ⟨v, hv, lt_of_le_of_ne (hPoint v hv) hNe⟩
      omega
    by_cases he : b v = 9
    · simp [he]
    · simpa only [highGradeCap, if_neg he, Nat.add_zero] using hEq
  · by_contra hNe
    have hStrict := sum_lt_sum hLow ⟨v, hv, lt_of_le_of_ne (hLow v hv) hNe⟩
    omega

/-- For a global independent twelve, at most four seven-spoke highs and
the four-unit deficit cap force width eight and exhaust the raw allowance.
A ninth spends a deficit unit beyond its outside choice. -/
theorem global_twelve_rank {g t outside ninths lowDeficit raw excess : ℕ}
    (hg : g ≤ 4) (hWidth : t ≤ g + outside)
    (hDeficit : outside + ninths ≤ lowDeficit) (hBudget : lowDeficit ≤ 4)
    (hRaw : 84 + excess ≤ raw) (hCeiling : raw ≤ 60 + 3 * t + ninths) :
    g = 4 ∧ t = 8 ∧ outside = 4 ∧ ninths = 0 ∧ lowDeficit = 4 ∧ raw = 84 ∧ excess = 0 := by
  omega

/-- In the forced global twelve, the eight selected highs consist of
four `(8,7)` highs and four `(8,6)` highs. Every selected low has grade
five, and no excess remains above the raw floor. -/
theorem global_twelve_exact_profile {V : Type*} (H L : Finset V) (b c : V → ℕ)
    (g excess : ℕ) (hg : g ≤ 4) (hSize : H.card + L.card = 12)
    (hHigh : ∀ v ∈ H, b v ≤ 9) (hLow : ∀ v ∈ L, b v ≤ 5)
    (hSpokes : ∀ v ∈ H, c v ≤ 7) (hNine : ∀ v ∈ H, b v = 9 → c v ≤ 5)
    (hSeven : (H.filter fun v => c v = 7).card ≤ g)
    (hBudget : (∑ v ∈ H, (7 - c v)) ≤ 4)
    (hRaw : 84 + excess ≤ (∑ v ∈ H, b v) + (∑ v ∈ L, b v)) :
    g = 4 ∧ H.card = 8 ∧ L.card = 4 ∧
      (H.filter fun v => c v = 7).card = 4 ∧ (H.filter fun v => c v = 6).card = 4 ∧
      (∀ v ∈ H, b v = 8 ∧ (c v = 7 ∨ c v = 6)) ∧ (∀ v ∈ L, b v = 5) ∧
      (∑ v ∈ H, (7 - c v)) = 4 ∧
      (∑ v ∈ H, b v) + (∑ v ∈ L, b v) = 84 ∧ excess = 0 := by
  have hSpokePartition :
      (H.filter fun v => c v < 7).card + (H.filter fun v => c v = 7).card = H.card := by
    have hFilter : (H.filter fun v => ¬ c v < 7) = (H.filter fun v => c v = 7) := by
      ext v
      simp only [mem_filter]
      exact and_congr_right fun hv => by have := hSpokes v hv; omega
    rw [← hFilter]
    exact card_filter_add_card_filter_not (fun v => c v < 7)
  have hWidth : H.card ≤ g + (H.filter fun v => c v < 7).card := by omega
  have hRawCap := chosen_raw_sum_le_grade_ceiling H L b hHigh hLow
  have hCeiling : (∑ v ∈ H, b v) + (∑ v ∈ L, b v) ≤
      60 + 3 * H.card + (H.filter fun v => b v = 9).card := by omega
  obtain ⟨hg', hCard, hOutside, hNinths, hDeficit, hRawSum, hExcess⟩ :=
    global_twelve_rank hg hWidth (outside_add_ninths_le_low_deficit H b c hNine)
      hBudget hRaw hCeiling
  have hLCard : L.card = 4 := by omega
  have hNoNine (v : V) (hv : v ∈ H) : b v ≠ 9 := by
    intro he
    have hPos : 0 < (H.filter fun v => b v = 9).card :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
    omega
  obtain ⟨hGrades, hChosenLow⟩ :=
    chosen_grades_of_exact_raw_sum H L b hHigh hLow (by omega)
  have hChosenSpokes := chosen_spokes_of_exact_low_deficit H b c hSpokes hNine (by omega)
  have hHighProfile (v : V) (hv : v ∈ H) : b v = 8 ∧ (c v = 7 ∨ c v = 6) := by
    have hSpoke := hChosenSpokes v hv
    simp only [if_neg (hNoNine v hv)] at hSpoke
    refine ⟨by simpa [hNoNine v hv] using hGrades v hv, ?_⟩
    split at hSpoke <;> omega
  have hSixFilter : (H.filter fun v => c v = 6) = (H.filter fun v => c v < 7) := by
    ext v
    simp only [mem_filter]
    exact and_congr_right fun hv => by
      rcases (hHighProfile v hv).2 with h | h <;> simp [h]
  exact ⟨hg', hCard, hLCard, by omega, by rw [hSixFilter]; exact hOutside,
    hHighProfile, hChosenLow, hDeficit, hRawSum, hExcess⟩

end Erdos151.Order67.ZeroRNineSix
