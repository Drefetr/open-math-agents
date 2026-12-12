import Order67ThirteenHighTwelvePositiveNineCoreRows

/-! Triangle-free restrictions on physical extension rows. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

theorem actual_extension_rows_triangle_free
    {G : SimpleGraph (Fin 67)} {n : Nat} {B : SimpleGraph (Fin 9)}
    {e : Fin 9 ↪ Fin 67} {f : Fin n ↪ Fin 67}
    {rows : Fin n → Finset (Fin 9)} {edges : Fin n → Fin n → Bool}
    (hCore : ∀ i j, B.Adj i j ↔ Bare G (e i) (e j))
    (hRows : ∀ i j, j ∈ rows i ↔ Bare G (f i) (e j))
    (hEdges : ∀ i j, edges i j = true ↔ Bare G (f i) (f j)) :
    (∀ i, AtlasIndependentMask B (rows i)) ∧
    (∀ i j, edges i j = true → Disjoint (rows i) (rows j)) ∧
    (∀ i j k, edges i j = true → edges j k = true → edges k i = true → False) := by
  refine ⟨?_,?_,?_⟩
  · intro i a ha b hb hab
    have h1 := (hRows i a).mp ha
    have h2 := (hRows i b).mp hb
    exact ((hCore a b).mp hab).2 ⟨f i,h1.1,h2.1⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (hRows i a).mp ha
    have h2 := (hRows j a).mp hb
    exact ((hEdges i j).mp hij).2 ⟨e a,h1.1.symm,h2.1.symm⟩
  · intro i j k hij hjk hki
    have h1 := (hEdges i j).mp hij
    have h2 := (hEdges j k).mp hjk
    have h3 := (hEdges k i).mp hki
    exact h1.2 ⟨f k,h3.1,h2.1.symm⟩

#print axioms actual_extension_rows_triangle_free
end Erdos151.Order67.HighCut
