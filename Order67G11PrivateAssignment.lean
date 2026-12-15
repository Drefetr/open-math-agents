import Order67G11CoreCharge
import Order67G11RepairBase

/-! Private repairs and assigned pairs at a degree-thirteen root. -/
namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

noncomputable def slots (G : SimpleGraph V) (v i : V) : Nat :=
  ((coverOutsiders G v).filter fun x => i ∈ contactUTarget G v x).card

noncomputable def skipped (G : SimpleGraph V) (v : V) (p : V → V) (X : Finset V) :=
  (coverOutsiders G v \ (G.neighborFinset v).image p) \ X

noncomputable def loss (G : SimpleGraph V) (v : V) (p : V → V) (X : Finset V) (i : V) :=
  ((skipped G v p X).filter (Bare G i)).card

structure Assignment (G : SimpleGraph V) (v : V) (p : V → V) (X : Finset V)
    (ends : V → Finset V) : Prop where
  h4 : G.CliqueFree 4
  cap : ∀ T, Safe G T → T.card ≤ 13
  hd : ∀ i, G.degree i ≤ 13
  size : G.degree v = 13
  priv : ∀ i ∈ G.neighborFinset v, p i ∈ repairGroup G v i ∧ Bare G (p i) i
  rest : X ⊆ coverOutsiders G v \ (G.neighborFinset v).image p
  many : ∀ x ∈ skipped G v p X, 2 < contactB G v x
  sub : ∀ x ∈ X, ends x ⊆ G.neighborFinset v
  two : ∀ x ∈ X, (ends x).card = 2
  unique : Set.InjOn ends X
  repair : ∀ x ∈ X, Safe G (insert x (G.neighborFinset v \ ends x))
  touch : ∀ x ∈ X, ∀ i ∈ ends x, Bare G x i ∨ i ∈ contactUTarget G v x
  clean : ∀ {i x y}, i ∈ G.neighborFinset v → x ∈ coverOutsiders G v →
    y ∈ coverOutsiders G v → G.Adj i x → G.Adj i y → G.Adj x y →
    i ∉ contactUTarget G v x → i ∉ contactUTarget G v y → Bare G v i
  bound : ∀ i ∈ markedNbrs G v, slots G v i + bareDegree G i ≤ 11 ∧
    (slots G v i + bareDegree G i = 11 →
      ∀ x ∈ coverOutsiders G v, ∀ y ∈ coverOutsiders G v,
        i ∈ contactUTarget G v x → i ∈ contactUTarget G v y → ¬G.Adj x y)
  total : 186 + 2*Repair.excess G v ≤ (∑ i ∈ G.neighborFinset v,
    if Bare G v i then 2*(bareDegree G i-1) else 2*bareDegree G i + slots G v i)

end Erdos151.Order67.G11.PrivatePath
