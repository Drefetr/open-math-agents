import Order67G11TripleBounds
import Order67G11DoubleRaw

/-! The baseline proof uses the raw improvement at degree thirteen
and any further clipped gains supplied at high roots. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open Double (rates)
open scoped Classical

def zeroBoost : Boost := fun _ _ _ => 0

theorem zeroBoost_available (G : SimpleGraph (Fin 67)) : Available G zeroBoost := by
  intro v h
  exact (h rfl).elim

theorem funds (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) {boost : Boost}
    (ok : Available G boost) : Funds G X m zeroBoost boost := by
  refine ⟨C,ok,?_,fun _ _ => rfl⟩
  intro v d b t hi
  rw [zeroBoost,add_zero]
  by_cases eq : d = 13
  · have h := Double.supply G X h4 cap v eq hi
    have p : b ≤ 13 := by
      have := original_partition G v
      unfold b
      unfold d at eq
      omega
    rw [eq,show increase 13 b = 4 by simp [increase,hi]]
    have all : ∀ i : Fin 14, (rates 26).raw 13 i.val 0 + 4 ≤ 190 := by decide
    exact (all ⟨b,Nat.lt_succ_of_le p⟩).trans (h.trans (Nat.le_add_right _ _))
  have raw := C.raw v
  change (rates 26).raw d b t + Double.increase d b ≤ _ at raw
  simpa only [increase,Double.increase,eq,false_and,if_false] using raw

#print axioms funds
end Erdos151.Order67.G11.Triple
