import order67_lean.selection32.Slack

/-! Sum the six comparisons of a fixed triple, then average over all deletion
roots. The loss and parity terms refer to the internal excess of J. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33

noncomputable section

def parityUnit (G : Host) (mode : Mode) : Int :=
  if mode = .parity ∧ deficit G - exc (J G) < 5 then 1 else 0

/-- C counts all six comparisons together. The unused amount is measured
before division by two, consistently for each root in R. -/
def ComparisonInputs (G : Host) (row : PriceCase) (c : Triple) (z : V → Fin 3 → Nat) : Prop :=
  ∃ extra : V → Int, (∀ x, fives G x → ∃ C : Int,
    2*C ≤ 3*(W G-36-2*M G) + 4*size3 G (outside G) c - 6*parityUnit G row.mode ∧
    6*66*564 + 2*highPenalty G z - 84*(highBare G x : Int) + extra x ≤ 116*C) ∧
    (row.mode = .slack → slackRequired G extra) ∧
    (row.mode ≠ .slack → ∀ x, fives G x → 0 ≤ extra x)

def margin (G : Host) (row : PriceCase) (S : Int) : Int :=
  87*W G - 58*M G + 14*MHH G + 116*(if supportSize G = 24 then 1 else 0) +
    3*546 + profile G (j G) - S - 174*parityUnit G row.mode - 87*1336

/-- Check33.system clears the slack denominator by 14NU. The 960NU
constant is included in slackGain, equivalently 30NU times the 32 highs. -/
def PriceInequality (G : Host) (row : PriceCase) (S : Int) : Prop :=
  if row.mode = .slack then
    slackGain G row.N row.U ≤ 14*(row.N : Int)*row.U*margin G row S
  else bareCost G ≤ margin G row S

variable {G : Host}

theorem bareCost_nonneg (G : Host) : 0 ≤ bareCost G := by
  apply Int.le_trans (Int.le_of_eq total_zero.symm)
  apply total_le
  intro x
  have le : highBare G x ≤ bareDegree G x := count_mono (fun _ h => h.2)
  by_cases hx : fives G x
  · have := hx.2
    simp only [keep,if_pos hx]
    omega
  · simp [keep,hx]

theorem rootGain_nonneg (k : K4Free G) (cap : Cap G) (v : V) : 0 ≤ rootGain G v := by
  have := degree_split G v
  have := (fee_bound (Nat.le_refl (bareDegree G v)) (by omega) (degree_le k cap v)).1
  unfold rootGain keep
  split <;> split <;> omega

private theorem truncation {n p r : Int} (hn : 0 ≤ n) (hr : 0 ≤ r) (le : n ≤ p) :
    p * max 0 (n-r) ≤ n * max 0 (p-r) := by
  by_cases h : n ≤ r
  · rw [Int.max_eq_left (by omega : n-r ≤ 0), Int.mul_zero]
    exact Int.mul_nonneg hn (by omega)
  · rw [Int.max_eq_right (by omega : 0 ≤ n-r), Int.max_eq_right (by omega : 0 ≤ p-r)]
    have := Int.mul_le_mul_of_nonneg_right le hr
    rw [Int.mul_sub,Int.mul_sub,Int.mul_comm n p]
    omega

theorem recovery_mono (k : K4Free G) (cap : Cap G) {n p : Nat} (le : n ≤ p) :
    (p : Int)*recovery G n ≤ (n : Int)*recovery G p := by
  unfold recovery
  rw [← total_mul,← total_mul]
  apply total_le
  intro v
  have t := truncation (n := n) (p := p) (r := bareTo G (active G) v)
    (by omega) (by omega) (by omega)
  have := Int.mul_le_mul_of_nonneg_left t (rootGain_nonneg k cap v)
  rw [← Int.mul_assoc, Int.mul_comm (p : Int), Int.mul_assoc,
      ← Int.mul_assoc (n : Int), Int.mul_comm (n : Int), Int.mul_assoc]
  exact this

private theorem scale_slack {N P U B E RN RP D m : Int} (n : 0 < N)
    (lo : N ≤ P) (hi : P ≤ U) (pos : 0 ≤ B)
    (roots : P*RN ≤ N*RP) (slack : RP + max 0 D + 960*P ≤ 7*E)
    (avg : 84*B + E ≤ P*(2*m)) :
    588*N*B + U*RN + N*D + 960*N*U ≤ 14*N*U*m := by
  have nn : 0 ≤ N := by omega
  have un : 0 ≤ U := by omega
  have pn : 0 ≤ P := by omega
  have bare := Int.mul_le_mul_of_nonneg_right hi (Int.mul_nonneg nn pos)
  have path : P*D ≤ U*max 0 D := by
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega : D ≤ max 0 D) pn)
    exact Int.mul_le_mul_of_nonneg_right hi (by omega)
  have ext := Int.mul_le_mul_of_nonneg_left roots un
  have inner := Int.mul_le_mul_of_nonneg_left path nn
  have bound : 588*B + RP + max 0 D + 960*P ≤ 14*P*m := by
    rw [Int.mul_assoc 14, Int.mul_left_comm P] at * <;> omega
  apply Int.le_of_mul_le_mul_left (a := P) _ (by omega)
  calc
    _ = 588*(P*(N*B)) + U*(P*RN) + N*(P*D) + 960*N*U*P := by grind
    _ ≤ 588*(U*(N*B)) + U*(N*RP) + N*(U*max 0 D) + 960*N*U*P := by omega
    _ = (N*U)*(588*B + RP + max 0 D + 960*P) := by grind
    _ ≤ (N*U)*(14*P*m) := Int.mul_le_mul_of_nonneg_left bound (Int.mul_nonneg nn un)
    _ = _ := by grind

private theorem scale_plain {P B E m : Int} (lo : 1 ≤ P)
    (hi : P ≤ 42) (pos : 0 ≤ B) (extra : 0 ≤ E)
    (avg : 84*B + E ≤ P*(2*m)) : B ≤ m := by
  have h := Int.mul_le_mul_of_nonneg_right hi pos
  rw [Int.mul_left_comm P] at avg
  apply Int.le_of_mul_le_mul_left (a := P) _ (by omega)
  omega

/-- §4, equation (1), with the same triple c and spoke counts z throughout.
No lower bound on the number of copies and no full-coverage premise occur. -/
theorem selection_score {row : PriceCase} {c : Triple}
    {s : V → Nat} {z : V → Fin 3 → Nat} {S : Int}
    (k : K4Free G) (cap : Cap G)
    (mem : row ∈ rows) (fits : row.Fits (exc (J G)).toNat (supportSize G) (count (fives G)))
    (budget : ∀ v, highs G v → s v ≤ j G v ∧ surplus s z v ≤ q (s v))
    (pair : highSum G (fun v => (j G v : Int)-s v) = MHH G)
    (save : S ≤ 102 * highSum G (fun v => (q (j G v) : Int) - surplus s z v))
    (size : size3 G (outside G) c ≤ M G + (if supportSize G = 24 then 1 else 0) +
      highSum G (surplus s z))
    (inp : ComparisonInputs G row c z) : PriceInequality G row S := by
  obtain ⟨extra,bounds,slack,plain⟩ := inp
  have charge := high_charge budget pair save
  have avg : 84*bareCost G + bonus G extra ≤ (count (fives G) : Int)*(2*margin G row S) := by
    unfold bareCost bonus
    rw [← total_mul, ← total_add, ← total_keep]
    apply total_le
    intro x
    by_cases h : fives G x
    · obtain ⟨C,upper,lower⟩ := bounds x h
      simp only [keep,if_pos h,margin]
      omega
    · simp [keep,h]
  obtain ⟨_,n,_,u,_⟩ := row_spec mem
  obtain ⟨_,_,_,low,hi⟩ := fits
  unfold PriceInequality
  split
  next h =>
    exact scale_slack (by omega) (by omega) (by omega) (bareCost_nonneg G)
      (recovery_mono k cap low) (slack h) avg
  next h =>
    apply scale_plain (by omega) (by omega) (bareCost_nonneg G) _ avg
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro x
    by_cases a : fives G x
    · simpa only [keep,if_pos a] using plain h x a
    · simp [keep,a]

end
end Erdos151.Order67.Selection32
