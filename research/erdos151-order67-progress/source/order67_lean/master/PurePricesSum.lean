import order67_lean.lowerprices.Domain

/-! Summing ordered endpoint rates on the bare graph. -/
namespace Erdos151.Order67.Master.PurePrices
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host}

theorem antisymm_total (f : V → V → Int) (h : ∀ x y, f x y + f y x ≤ 0) :
    Exterior41.total (fun x => Exterior41.total (fun y => keep (Bare G x y) (f x y))) ≤ 0 := by
  let t := fun x y => keep (Bare G x y) (f x y)
  have nonpos : Exterior41.total (fun x => Exterior41.total (t x)) +
      Exterior41.total (fun y => Exterior41.total (fun x => t x y)) ≤ 0 := by
    rw [← total_add,← total_zero]
    apply Exterior41.total_le
    intro x
    rw [← total_add,← total_zero]
    apply Exterior41.total_le
    intro y
    have sym : Bare G y x ↔ Bare G x y :=
      ⟨fun e => ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩,
        fun e => ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩⟩
    unfold t
    rw [sym]
    unfold keep
    split
    · exact h x y
    exact Int.le_refl _
  rw [← transpose t] at nonpos
  change Exterior41.total (fun x => Exterior41.total (t x)) ≤ 0
  omega

theorem bare_total (x : V) (u v : Int) :
    Exterior41.total (fun y => keep (Bare G x y) (if 6 ≤ bareDegree G y then u else v)) =
      (highBare G x : Int) * u + ((bareDegree G x : Int) - highBare G x) * v := by
  unfold highBare bareDegree
  rw [Int.sub_mul,← total_keep,← total_keep,← total_keep,← total_sub,← total_add]
  apply total_congr
  intro y
  unfold keep
  by_cases e : Bare G x y <;> by_cases a : 6 ≤ count (Bare G y) <;> simp [a,e]

end Erdos151.Order67.Master.PurePrices
