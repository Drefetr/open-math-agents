import Order67G11ExtendedThresholds
import Order67G11TripleFunds
import Order67G11ThreeFloor

/-! The degree-thirteen improvement uses raw supply. It is compatible
with each available schedule of clipped bounds. -/
namespace Erdos151.Order67.G11.Extended
open Finset SimpleGraph G12 Generalisation12.Luna
open Double (rates)
open scoped Classical

theorem raw_funds (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m) {boost : Triple.Boost}
    (ok : Triple.Available G boost) : Triple.Funds G X m rawPlus boost := by
  refine ⟨C,ok,?_,?_⟩
  · intro v d b t hi
    by_cases eq : d = 13
    · have h := (Three.next_floor G v h4 cap eq hi).trans (unclipped_price_bound G X v)
      have p : b ≤ 13 := by
        have := original_partition G v
        unfold b
        unfold d at eq
        omega
      rw [eq,show Triple.increase 13 b = 4 by simp [Triple.increase,hi],
        show rawPlus 13 b t = 2 by simp [rawPlus,hi]]
      have all : ∀ i : Fin 14, (rates 26).raw 13 i.val 0 + 4 + 2 ≤ 192 := by decide
      exact (all ⟨b,Nat.lt_succ_of_le p⟩).trans (h.trans (Nat.le_add_right _ _))
    have raw := C.raw v
    change (rates 26).raw d b t + Double.increase d b ≤ _ at raw
    simpa only [Triple.increase,Double.increase,rawPlus,eq,false_and,if_false,add_zero] using raw
  intro v small
  exact if_neg (by omega)

#print axioms raw_funds
end Erdos151.Order67.G11.Extended
