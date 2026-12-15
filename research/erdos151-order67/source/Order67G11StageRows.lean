import Order67Generalisation12Stages
import Order67G11Bounds

/-! The lower-order labelled graph bounds for both physical reductions.
The weight-39 column and the inherited forbidden-degree budget are used
together at cap eleven. At cap twelve the weight-31 column applies directly. -/
namespace Erdos151.Order67.G11
open G12 Generalisation12.Luna
open scoped Classical

/-- At orders 50, 51 and 53 the P39 lower bound is below the P31 target.
Bounding B forces enough marked edges to make up the difference. -/
private theorem from39 {n e b : Nat} (lo : 48 ≤ n) (hi : n ≤ 53)
    (budget : 2*b ≤ n*5 + 13*5)
    (price : table11.price n ≤ 61*(e : Int) + 39*(b : Int)) :
    rawFloor wideStage60 n ≤ 69*(e : Int) + 31*(b : Int) := by
  interval_cases n <;>
    norm_num [rawFloor, wideStage60, rawStage60, childBase, childMax,
      Table.price, Table.stop, table11] at price ⊢ <;> omega

theorem wide_rows60 : WeightedRows wideStage60 48 53 := by
  intro V _ _ L _ _ cls lo hi _
  have price := (table11_sound L cls.1 cls.2.1 (cls.2.2.1.trans (by decide))
    (fun v => (cls.2.2.2 v).trans (by decide))).2
  have budget := forbidden_budget_cap10 L cls.2.2.2
  have count := cls.2.2.1
  rw [scaledPotential_split] at price ⊢
  exact from39 (e := L.graph.edgeFinset.card) (b := L.forbidden.edgeFinset.card)
    lo hi (by omega) price

theorem raw_rows60 : WeightedRows rawStage60 48 52 := by
  intro V _ _ L _ _ cls lo hi first
  refine le_trans ?_ (wide_rows60 L cls lo (hi.trans (by decide)) first)
  generalize Fintype.card V = n at lo hi ⊢
  interval_cases n <;> decide +kernel

theorem raw_rows67 : WeightedRows rawStage67 55 59 := by
  intro V _ _ L _ _ cls lo hi _
  have price := (table31_sound L cls.1 cls.2.1 (cls.2.2.1.trans (by decide))
    (fun v => (cls.2.2.2 v).trans (by decide))).2
  refine le_trans ?_ price
  generalize Fintype.card V = n at lo hi ⊢
  interval_cases n <;> decide +kernel

#print axioms wide_rows60
#print axioms raw_rows60
#print axioms raw_rows67
end Erdos151.Order67.G11
