import order67_lean.master.Conflict37

/-! Partition the one-contact outsiders by the high/low status of
the contact. Charge each group only for members beyond a common quota. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.anchor from order67_lean.lowerprices.Pure
local notation "sumV" => Exterior41.total
variable {G : Host} {x : V}

private def via (G : Host) (x : V) (P : Set67) : Set67 :=
  fun u => singles G x u ∧ ∃ y, Reduction.Bare G x y ∧ P y ∧ Reduction.Bare G u y

private theorem quota (G : Host) (x : V) (P : Set67) (n : Nat) :
    let A := fun y => Reduction.Bare G x y ∧ P y
    (((count (via G x P) : Int) - n * (count A : Int)).toNat : Int) ≤
      sumV (fun y => keep (A y) ((count (Pure.single G x y) - n : Nat) : Int)) := by
  intro A
  let hit := fun u y => keep (A y ∧ Pure.single G x y u) 1
  have bound (u : V) : keep (via G x P u) 1 ≤ sumV (hit u) := by
    unfold hit
    rw [indicator]
    by_cases h : via G x P u
    · rw [keep,if_pos h]
      obtain ⟨⟨l,b⟩,y,e,p,r⟩ := h
      have le : count (fun v => v = y) ≤ count (fun y => A y ∧ Pure.single G x y u) :=
        count_mono fun v h => h.symm ▸ ⟨⟨e,p⟩,l,b,e.1,r⟩
      rw [count_singleton] at le
      exact Int.ofNat_le.mpr le
    simp [keep,h]
  have up (y : V) : sumV (fun u => hit u y) ≤
      keep (A y) n + keep (A y) ((count (Pure.single G x y) - n : Nat) : Int) := by
    unfold hit
    by_cases hy : A y
    · simp only [hy,true_and,indicator]
      simp only [keep,if_true]
      omega
    simp [hy,keep]
  have nonneg : 0 ≤ sumV (fun y => keep (A y) ((count (Pure.single G x y) - n : Nat) : Int)) := by
    rw [← total_zero]
    apply total_le
    intro y
    unfold keep
    split <;> omega
  have l := total_le bound
  have r := total_le up
  rw [indicator,transpose hit] at l
  rw [total_add,total_keep,Int.mul_comm] at r
  omega

theorem excessBound (pure : degree G x = Reduction.bareDegree G x) (n : Nat) :
    (((count (singles G x) : Int) - j G x - (n : Int) * highBare G x).toNat : Int) +
      (((j G x : Int) - (n : Int) * ((Reduction.bareDegree G x : Int) - highBare G x)).toNat : Int) ≤
    sumV (fun y => keep (Reduction.Bare G x y) ((count (Pure.single G x y) - n : Nat) : Int)) := by
  let low := fun y => ¬ high G y
  let L := fun y => Reduction.Bare G x y ∧ low y
  let H := fun y => Reduction.Bare G x y ∧ high G y
  have size : (count L : Int) = (Reduction.bareDegree G x : Int) - highBare G x := by
    change _ = (count (Reduction.Bare G x) : Int) - (count H : Int)
    rw [← indicator,← indicator,← indicator,← total_sub]
    apply total_congr
    intro y
    by_cases h : high G y <;> simp [H,L,low,h,keep]
  have part : count (singles G x) ≤ count (via G x (high G)) + j G x := by
    apply count_cover_le
    intro u hu
    have ex : ∃ y, G.adj x y ∧ Reduction.Bare G u y := by
      apply Classical.byContradiction
      intro no
      have nil : Pay.B G x u = 0 := count_empty fun y h => no ⟨y,h⟩
      have := hu.2
      omega
    obtain ⟨y,e,b⟩ := ex
    by_cases h : high G y
    · exact .inl ⟨hu,y,Pure.anchor pure e,h,b⟩
    exact .inr ⟨hu,y,Pure.anchor pure e,h,b⟩
  have highQ := quota G x (high G) n
  have lowQ := quota G x low n
  change (((j G x : Int) - n * (count L : Int)).toNat : Int) ≤ _ at lowQ
  rw [size] at lowQ
  have cost : ∀ f : V → Int, sumV (fun y => keep (Reduction.Bare G x y) (f y)) =
      sumV (fun y => keep (H y) (f y)) + sumV (fun y => keep (L y) (f y)) := by
    intro f
    rw [← total_add]
    apply total_congr
    intro y
    by_cases h : high G y <;> simp [H,L,low,h,keep]
  rw [cost (fun y => ((count (Pure.single G x y) - n : Nat) : Int))]
  refine Int.add_le_add ?_ lowQ
  refine Int.le_trans ?_ highQ
  change _ ≤ (((count (via G x (high G)) : Int) - n * (highBare G x : Int)).toNat : Int)
  omega

end Erdos151.Order67.Master.Conflict37
