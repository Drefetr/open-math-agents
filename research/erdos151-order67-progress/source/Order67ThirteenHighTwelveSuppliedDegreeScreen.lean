import Order67ThirteenHighTwelveWordScreen
import Mathlib.Data.Fintype.Fin

/-! Necessary grade and high-degree tests on one supplied thirteen-label profile. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

structure Profile where
  marks : Nat
  rows : Array Nat
  grades : Array Nat
  deriving Inhabited

def Profile.d (p : Profile) (i : Fin 13) := pop13 (row p.rows i)
def Profile.b (p : Profile) (i : Fin 13) := row p.grades i

def DegreeTest (p : Profile) : Prop :=
  (p.marks ≤ 2 → ∃ i : Fin 13, 10 ≤ p.b i ∧ 5 ≤ p.d i) ∧
  (p.marks = 3 → (∃ i : Fin 13, 3 ≤ p.d i) ∧
    ((∀ i : Fin 13, p.d i ≤ 3) → ∃ i : Fin 13, p.d i ≤ 2 ∧ 7+p.d i ≤ p.b i ∧
      (8 ≤ p.b i → p.b i = 7+p.d i)))

instance (p : Profile) : Decidable (DegreeTest p) := by unfold DegreeTest; infer_instance

end Erdos151.Order67.RankTwelveProfile
