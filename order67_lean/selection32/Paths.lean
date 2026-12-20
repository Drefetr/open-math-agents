import order67_lean.selection32.ComparisonMass
import order67_lean.selection32.Score

/-! Sum the local slack claims in the deletion variable. In particular,
the signed path corrections need not themselves be positive. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
noncomputable section

def gainAt (G : Host) (x : V) :=
  total fun y => keep (¬ Bare G y x) (rootGain G y)

def pointLoad (G : Host) (z x : V) :=
  4 * keep (Bare G z x) 1 + 2 * keep ((marked G).adj z x) 1

def outerAt (G : Host) (x : V) :=
  total fun z => (bareTo G (outerRoot G) z : Int) * pointLoad G z x

def activeAt (G : Host) (x : V) :=
  total fun z => keep (active G z ∧ (marked G).adj z x) (bareTo G (active G) z : Int)

def localSlack (G : Host) (x : V) : Int :=
  gainAt G x + 21*outerAt G x + 60*activeAt G x + 960

variable {G : Host}

private theorem bare_partition (G : Host) (z : V) :
    bareTo G (outerRoot G) z +
    bareTo G (fun y => outside G y ∧ ¬ outerRoot G y) z +
    bareTo G (active G) z = bareDegree G z := by
  have part : bareTo G (outerRoot G) z +
      bareTo G (fun y => outside G y ∧ ¬ outerRoot G y) z = bareTo G (outside G) z := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ h => ⟨h.1.1,h.2⟩)
        (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h t => t.1.2 h.1)
    · apply count_cover_le
      intro v h
      by_cases r : outerRoot G v
      · exact .inl ⟨r,h.2⟩
      · exact .inr ⟨⟨h.1,r⟩,h.2⟩
  rw [part,Nat.add_comm]
  exact partition_degree (bareGraph G) (active G) z

theorem bare_separated (k : K4Free G) (cap : Cap G) (z : V) :
    highBare G z + bareTo G (active G) z ≤ bareDegree G z :=
  count_disjoint_le (fun _ h => h.2) (fun _ h => h.2) (fun _ h t => high_out k cap h.1 t.1)

private theorem off_mass (G : Host) (S : Set67) :
    total (fun y => keep (S y) (bareDegree G y : Int)) =
    total (fun z => (bareTo G S z : Int)) := by
  let all : Set67 := fun _ => True
  have h : ∀ y, into (bareGraph G) all y = bareDegree G y := by
    intro y
    exact Nat.le_antisymm (count_mono (fun _ h => h.2)) (count_mono (fun _ h => ⟨trivial,h⟩))
  have e := mass_symm (bareGraph G) S all
  unfold mass at e
  simp only [h] at e
  simp only [keep,all,if_true] at e ⊢
  exact e

private theorem tail_bound {t p u v w : Int} (ht : t ≤ p+u)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hw : 0 ≤ w) (h : w ≤ v) :
    t*w - (p+u)*max 0 (v-16) - 16*u ≤ p*w := by
  have a := Int.mul_le_mul_of_nonneg_right ht hw
  have b := Int.mul_le_mul_of_nonneg_left (by omega : w ≤ 16 + max 0 (v-16)) hu
  have c := Int.mul_nonneg hp (by omega : 0 ≤ max 0 (v-16))
  rw [Int.add_mul] at a
  rw [Int.mul_add,Int.mul_comm u 16] at b
  rw [Int.add_mul]
  omega

/-- All bare endpoints outside the exterior root class are charged once. -/
theorem pathJ_bound (k : K4Free G) (cap : Cap G) :
    pathJ G ≤ total (fun z => (bareTo G (outerRoot G) z : Int) * load G (fives G) z) := by
  unfold pathJ
  rw [off_mass, ← total_mul, ← total_sub]
  apply total_le
  intro z
  have p := bare_partition G z
  have h := bare_separated k cap z
  have b : bareTo G (fives G) z ≤ bareTo G (active G) z :=
    count_mono fun _ e => ⟨e.1.1,e.2⟩
  have a : into (marked G) (fives G) z ≤ into (marked G) (active G) z :=
    count_mono fun _ e => ⟨e.1.1,e.2⟩
  rw [show (bareDegree G z : Int) - bareTo G (active G) z =
    bareTo G (outerRoot G) z + (bareTo G (fun y => outside G y ∧ ¬ outerRoot G y) z : Int)
    by omega]
  apply tail_bound <;> first | omega | unfold load; omega

theorem pathB_bound (k : K4Free G) (cap : Cap G) :
    pathB G ≤ total (fun z => keep (active G z)
      ((bareTo G (active G) z : Int) * into (marked G) (fives G) z)) := by
  apply total_le
  intro z
  by_cases h : active G z
  · simp only [keep,if_pos h]
    have a : into (marked G) (fives G) z ≤ into (marked G) (active G) z :=
      count_mono fun _ e => ⟨e.1.1,e.2⟩
    have b := bare_separated k cap z
    have t := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr a)
      (by omega : 0 ≤ (bareDegree G z : Int) - highBare G z - bareTo G (active G) z)
    rw [Int.sub_mul] at t
    omega
  · simp [keep,h]

theorem sum_outerAt (G : Host) : bonus G (outerAt G) =
    total (fun z => (bareTo G (outerRoot G) z : Int) * load G (fives G) z) := by
  unfold bonus outerAt
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro z
  unfold load bareTo into
  rw [← indicator (fun y => fives G y ∧ Bare G z y),
      ← indicator (fun y => fives G y ∧ (marked G).adj z y),
      ← total_mul, ← total_mul, ← total_add, ← total_mul]
  apply total_congr
  intro x
  by_cases f : fives G x <;> by_cases b : Bare G z x <;>
    by_cases m : (marked G).adj z x <;> simp [pointLoad,keep,f,b,m]

theorem sum_activeAt (G : Host) : bonus G (activeAt G) =
    total (fun z => keep (active G z)
      ((bareTo G (active G) z : Int) * into (marked G) (fives G) z)) := by
  unfold bonus activeAt
  simp only [take_out]
  rw [transpose]
  apply total_congr
  intro z
  unfold into
  rw [← indicator, ← total_mul,take_out]
  apply total_congr
  intro x
  by_cases f : fives G x <;> by_cases a : active G z <;>
    by_cases e : (marked G).adj z x <;> simp [keep,f,a,e]

theorem sum_gainAt (k : K4Free G) (cap : Cap G) :
    recovery G (count (fives G)) ≤ bonus G (gainAt G) := by
  unfold bonus gainAt
  simp only [take_out]
  rw [transpose]
  apply total_le
  intro y
  let miss : Set67 := fun x => fives G x ∧ ¬ Bare G y x
  have split : count (fives G) ≤ count miss + bareTo G (active G) y := by
    apply count_cover_le
    intro x h
    by_cases e : Bare G y x
    · exact .inr ⟨h.1,e⟩
    · exact .inl ⟨h,e⟩
  have eq : total (fun x => keep (fives G x) (keep (¬ Bare G y x) (rootGain G y))) =
      (count miss : Int) * rootGain G y := by
    rw [← total_keep]
    apply total_congr
    intro x
    by_cases f : fives G x <;> by_cases b : Bare G y x <;> simp [keep,f,miss,b]
  rw [eq,Int.mul_comm (count miss : Int)]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (rootGain_nonneg k cap y)

theorem slack_of_roots (k : K4Free G) (cap : Cap G) {extra : V → Int}
    (loc : ∀ x, fives G x → localSlack G x ≤ 7*extra x) :
    slackRequired G extra := by
  have s : bonus G (gainAt G) + 21*bonus G (outerAt G) + 60*bonus G (activeAt G) +
      (count (fives G) : Int)*960 ≤ 7*bonus G extra := by
    unfold bonus
    rw [← total_keep, ← total_mul, ← total_add, ← total_mul, ← total_add, ← total_add,
      ← total_mul]
    apply total_le
    intro x
    by_cases f : fives G x
    · simp only [keep,if_pos f]
      exact loc x f
    · simp [keep,f]
  have oj : 0 ≤ bonus G (outerAt G) := by
    rw [sum_outerAt]
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro z
    unfold load
    exact Int.mul_nonneg (by omega) (by omega)
  have ab : 0 ≤ bonus G (activeAt G) := by
    rw [sum_activeAt]
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro z
    unfold keep
    split
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.le_refl _
  have jbound := pathJ_bound k cap
  have bbound := pathB_bound k cap
  rw [← sum_outerAt] at jbound
  rw [← sum_activeAt] at bbound
  have := sum_gainAt k cap
  unfold slackRequired
  omega

end
end Erdos151.Order67.Selection32
