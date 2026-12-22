import Order67G11LiveEightCoincide
import Order67G11CoreEight

/-! Structural bounds for residual unions of critical supports. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin n)} {R S : Finset (Fin n)}


private theorem eightInput (G Q : SimpleGraph (Fin n)) (c : Critical G Q) :
    8 * (active Q).card + 8 ≤ 2 * Q.edgeFinset.card := c.excess_eight

private theorem cleanInput (G Q : SimpleGraph (Fin n)) (c : Critical G Q) :
    Six.NoDiamond Q := fun {_ _ _ _} => c.no_all_light_diamond

private theorem densityInput (G Q : SimpleGraph (Fin n)) (c : Critical G Q) :
    (∀ v ∈ active Q, Q.degree v ≤ 40) →
    398 * (active Q).card ≤ 48 * (2 * Q.edgeFinset.card) := c.excess_density

theorem live_minimum_eight (ne : (live G R).Nonempty) :
    21 ≤ (live G R).card ∧ 8 ≤ liveExcess G R :=
  LiveEight.minimum (eightInput G) ne

theorem live_dense_eight (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    2 * (live G R).card ≤ 10 * (densePool G univ).card + liveExcess G R :=
  LiveEight.dense (cleanInput G) R

theorem live_restrict_eight (h4 : G.CliqueFree 4) (sub : S ⊆ R) {x}
    (hx : x ∈ live G R \ live G S) :
    let q := insideMarked G (live G R) x - 8
    let c := (live G R \ live G S).card
    liveExcess G S + (if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))) ≤
      liveExcess G R :=
  LiveEight.drop (eightInput G) h4 sub hx

theorem live_drop_eight (h4 : G.CliqueFree 4) {x} (lx : x ∈ live G R) :
    let S := R.erase x
    let q := insideMarked G (live G R) x - 8
    let c := (live G R \ live G S).card
    liveExcess G S + (if 21 ≤ c then 8 else max (8+q) (8*c+2*q-2*(c*c/3))) ≤
      liveExcess G R := by
  intro S
  exact live_restrict_eight h4 (show S ⊆ R from erase_subset _ _) (x := x)
    (mem_sdiff.mpr ⟨lx,fun h => notMem_erase _ _ (live_subset G S h)⟩)

theorem live_coincide_eight (small : liveExcess G R < 16) {Q}
    (c : Critical G Q) (sub : active Q ⊆ R) : active Q = live G R :=
  LiveEight.coincide (eightInput G) small c sub

theorem live_density_eight (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    14 * (live G R).card ≤ 48 * liveExcess G R ∨ 16 ≤ liveExcess G R :=
  LiveEight.density (eightInput G) (densityInput G) R

#print axioms live_minimum_eight
#print axioms live_dense_eight
#print axioms live_drop_eight
#print axioms live_coincide_eight
#print axioms live_density_eight
end Erdos151.Order67.G11Core