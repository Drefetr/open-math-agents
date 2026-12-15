import Order67G11Check
import Order67G11Colour

/-! Interpret a checked G11 comparison test on the actual hereditary graph. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph RootedColoring Generalisation12.Luna
open scoped Classical

theorem checkColour_labelled {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    {H D s j : Nat} {goal : Option Nat}
    (hs : s ≤ 13) (hj : j ≤ 50) (h4 : L.graph.CliqueFree 4)
    (cap : ∀ T, Generalisation12.Luna.Safe L T → T.card ≤ s)
    (hH : Generalisation12.Luna.highCount L ≤ H) (hD : ∀ v, L.forbidden.degree v ≤ D)
    (c : V → V → Bool) (good : GoodEdgeColoring (markedGraph L) c)
    (ok : checkColour H D s (Fintype.card V) j goal = true) :
    ∃ r, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j L := by
  have hB : L.forbidden.edgeFinset.card ≤ budget H D s (Fintype.card V) :=
    forbidden_budget_caps L h4 cap hH hD
  obtain ⟨t,ht,hf,hw⟩ := colourable_weighted L hs h4 cap c good hB
  simp only [checkColour, ht, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with h | h
  · exact (h.not_ge hf).elim
  · cases goal with
    | none => contradiction
    | some r =>
      exact ⟨r,rfl,(of_decide_eq_true h).trans (hw j hj)⟩

theorem checkColour_sound {n H D s j : Nat} {goal : Option Nat} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (hs : s ≤ 13) (hj : j ≤ 50) (ok : checkColour H D s n j goal = true)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    ∃ r, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) := by
  obtain ⟨c,good⟩ := good
  exact checkColour_labelled (labelOriginal G) hs hj h4 cap
    ((original_high_count G).trans_le hH) (fun v => (forbidden_degree_of_original G v).trans_le (hD v))
    c good (by simpa only [Fintype.card_fin] using ok)

#print axioms checkColour_labelled
#print axioms checkColour_sound
end Erdos151.Order67.G11
