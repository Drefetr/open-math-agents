import Order67ElevenAnchorProfileData

/-! Arithmetic row forced by the two live residue shapes at score below 73. -/
namespace Erdos151.Order67

private def remainingScoreCheck : List Nat → Bool
  | [s, z, e, _, _, c₂, c₃] =>
      decide (((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9)) → s < 73 →
        z = 5 ∧ 0 < c₂ ∧ c₃ = 9)
  | _ => false

private theorem remainingScore_checked : elevenAnchorProfiles73.all remainingScoreCheck = true := by
  decide +kernel

theorem eleven_low_remaining_profile {s z e c₀ c₁ c₂ c₃ : Nat}
    (h : [s, z, e, c₀, c₁, c₂, c₃] ∈ elevenAnchorProfiles73)
    (hShape : (z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9)) (hLow : s < 73) :
    z = 5 ∧ 0 < c₂ ∧ c₃ = 9 := by
  have hCheck := (List.all_eq_true.mp remainingScore_checked) _ h
  change decide (((z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9)) → s < 73 →
    z = 5 ∧ 0 < c₂ ∧ c₃ = 9) = true at hCheck
  exact of_decide_eq_true hCheck hShape hLow

/-- A physical four-vertex bound in the nine-saturated case eliminates the last score below 73. -/
theorem eleven_remaining_score_ge_seventy_three {s z e c₀ c₁ c₂ c₃ : Nat}
    (h : [s, z, e, c₀, c₁, c₂, c₃] ∈ elevenAnchorProfiles73)
    (hShape : (z = 5 ∧ e = 5) ∨ (z = 6 ∧ e = 9))
    (hFour : c₃ = 9 → 0 < c₂ → z ≤ 4) : 73 ≤ s := by
  apply Nat.le_of_not_lt
  intro hLow
  obtain ⟨hFive, hTwo, hNine⟩ := eleven_low_remaining_profile h hShape hLow
  have hBound : 5 ≤ 4 := hFive ▸ hFour hNine hTwo
  exact (by decide : ¬ 5 ≤ 4) hBound

/-- The private-group profile excludes any five-vertex row with nine saturated
anchors and at least one size-two group. -/
def elevenRemainingRows (z e : Nat) : List (List Nat) :=
  elevenAnchorProfiles73.filter fun row => match row with
    | [_, z', e', _, _, c₂, c₃] =>
        decide (z' = z ∧ e' = e ∧ ¬ (z' = 5 ∧ c₃ = 9 ∧ 0 < c₂))
    | _ => false

/-- Exact arithmetic rows left after both shape exclusions and the nine-saturated argument. -/
theorem eleven_remaining_rows_after_two_active :
    elevenRemainingRows 5 5 =
      [[73,5,5,0,0,4,7], [73,5,5,0,1,2,8], [73,5,5,0,2,0,9]] ∧
    elevenRemainingRows 6 9 =
      [[73,6,9,0,0,6,5], [73,6,9,0,1,4,6], [73,6,9,0,2,2,7],
       [73,6,9,0,3,0,8], [73,6,9,1,1,1,8]] := by
  decide +kernel

theorem eleven_remaining_row_count :
    (elevenRemainingRows 5 5).length = 3 ∧ (elevenRemainingRows 6 9).length = 5 ∧
    ((elevenRemainingRows 5 5 ++ elevenRemainingRows 6 9).map (·.head?)) =
      List.replicate 8 (some 73) := by
  rw [eleven_remaining_rows_after_two_active.1, eleven_remaining_rows_after_two_active.2]
  decide

end Erdos151.Order67
