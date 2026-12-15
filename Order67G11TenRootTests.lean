import Order67G11ZeroPay
import Order67G11ZeroAtlas

/-! Numerical interface on the existing cover data. The degree is
measured in the numbered link and every membership counted here is an
actual anchor membership. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset ZeroCover
open scoped Classical

def incidence {n : Nat} (D : Data n) (i : Fin n) :=
  (D.S.filter fun y => D.belongs y i).card

structure Bounds {n : Nat} (D : Data n) (g : Link n) : Prop where
  six : n = 6 → 4 ≤ (univ.filter fun i => 2 ≤ incidence D i).card
  six_low : n = 6 → (∑ y ∈ D.S, D.cost y) ≤ 7 →
    ∀ i, 2 ≤ incidence D i ∧ 3 ≤ (univ.filter fun j => g i j).card
  seven : n = 7 → 12 ≤ (∑ y ∈ D.S, D.cost y) ∧
    (∀ i, 2 ≤ incidence D i) ∧ 16 ≤ ∑ i, incidence D i
  eight : n = 8 → 14 ≤ (∑ y ∈ D.S, D.cost y) ∧
    (∀ i, 2 ≤ incidence D i) ∧ 21 ≤ ∑ i, incidence D i

def Tested : Prop :=
  ∀ {n : Nat}, 6 ≤ n → n ≤ 8 → ∀ c ∈ ZeroAtlas.catalog n, ∀ D : Data n,
    D.Valid (adj n c) → Bounds D (adj n c)

end Erdos151.Order67.G11.PureAnchor.Ten
