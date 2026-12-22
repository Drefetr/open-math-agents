import order67_lean.master.FuelClean

/-! Tight raw supply leaves no slack in the repair columns or in the
transfer from marked-link units to actual common-neighbour contacts. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LowerPrices.Pay
open scoped Classical
variable {G : Host} {r : V → Nat} {v : V}

theorem tight_columns (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (tight : basic G v ≤ 186) : FullColumns G v := by
  have rows := Exterior41.total_le (row_bound k cap d)
  rw [total_add,total_keep,transpose] at rows
  have size : 53 ≤ count (outsider G v) := by
    let W := fun x => outsider G v x ∨ G.adj v x
    have first : count W ≤ count (outsider G v) + degree G v := count_cover_le fun _ h => h
    have second : count (fun _ : V => True) ≤ count W + count (fun t => t = v) := by
      apply count_cover_le
      intro t _
      by_cases e : t = v
      · exact .inr e
      by_cases a : G.adj v t
      · exact .inl (.inr a)
      exact .inl (.inl ⟨e,a⟩)
    rw [count_all,count_singleton] at second
    omega
  intro i vi
  have top := col_bound k cap d i
  rw [keep,if_pos vi] at top
  apply Int.le_antisymm top
  apply Int.le_of_not_gt
  intro less
  have cols : Exterior41.total (fun y => Exterior41.total (fun x => weightAt G v x y) +
      keep (y = i) 1) ≤ Exterior41.total (fun y => keep (G.adj v y) 2) := by
    apply Exterior41.total_le
    intro y
    by_cases eq : y = i
    · subst y
      simp only [keep,if_pos vi,if_true]
      omega
    rw [keep,if_neg eq,Int.add_zero]
    exact col_bound k cap d y
  rw [total_add,indicator,count_singleton,total_keep] at cols
  change count (G.adj v) = 13 at d
  unfold basic at tight
  omega

theorem tight_fuel (k : K4Free G) (cap : Cap G) (d : degree G v = 13) (L : Links G r)
    (raw : rawSupply G (income L) v = 186 + 2 * fuel G v) :
    FullColumns G v ∧ CleanSupports G v ∧
      Exterior41.total (fun x => keep (outsider G v x) (Pay.cost G v x)) = 186 + 2 * fuel G v := by
  have sum : Exterior41.total (fun x => keep (outsider G v x) (Pay.cost G v x)) =
      Exterior41.total (fun x => keep (outsider G v x) (U G v x : Int)) + 2 * rawBare G v := by
    rw [rawBare_eq,← total_mul,← total_add]
    apply total_congr
    intro x
    by_cases h : outsider G v x <;> simp [Pay.cost,keep,h,Int.add_comm]
  have lower : basic G v + 2 * fuel G v ≤
      Exterior41.total (fun x => keep (outsider G v x) (Pay.cost G v x)) := by
    unfold basic fuel
    rw [← total_mul,← total_add]
    apply Exterior41.total_le
    intro x
    by_cases h : outsider G v x <;> simp [Pay.cost,keep,h] <;> omega
  have funds : Exterior41.total (fun x => keep (outsider G v x) (U G v x : Int)) ≤ income L v :=
    L.cover v
  have := basic13 k cap d
  unfold rawSupply at raw
  exact ⟨tight_columns k cap d (by omega),clean_supports L (by omega),by omega⟩

end Erdos151.Order67.Master
