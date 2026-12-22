import Order67G11Colour
import Order67G11RootSums

/-! A colourable marked graph has two triangle-free comparisons. Counting
the bare edges in each one gives the lower bound on the degree sum below. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph RootedColoring Generalisation12.Luna
open scoped Classical

theorem colour_degree_total {n s t : Nat} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13)
    (look : (triangleRow s)[n]? = some t)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    4 * (t : Int) ≤ ∑ v, ((G.degree v : Int) + bareDegree G v) := by
  obtain ⟨c,good⟩ := good
  obtain ⟨t',entry,_,lower⟩ := colourable_weighted (labelOriginal G) hs h4 cap c good le_rfl
  rw [Fintype.card_fin,look,Option.some.injEq] at entry
  subst t'
  have price := lower 50 le_rfl
  have total := degree_identity G 50
  have atRoot (v : Fin n) :
      100*(G.degree v : Int) - (50 : Nat)*Int.ofNat (G.degree v-bareDegree G v) =
        50*((G.degree v : Int)+bareDegree G v) := by
    rw [Int.ofNat_eq_natCast,original_partition G v,Nat.add_sub_cancel_left]
    omega
  simp_rw [atRoot] at total
  rw [← mul_sum] at total
  omega

theorem colour_degree_total67 (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    1272 ≤ ∑ v, ((G.degree v : Int) + bareDegree G v) :=
  colour_degree_total G h4 cap le_rfl (t := 318) TriangleFloor.elementary_lookups.1 good

#print axioms colour_degree_total67
end Erdos151.Order67.G11
