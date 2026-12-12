import Order67Reduction

/-! A safe set in a low reservoir can add at most five to eight independent highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem eight_independent_highs_disjoint_safe_low_bound
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13)
    (S D T : Finset (Fin 67)) (hS : G.IsIndepSet S) (hS8 : S.card = 8)
    (hDis : Disjoint S D) (hTsub : T ⊆ D) (hT : Safe G T)
    (hMiss : ∀ s ∈ S, ∀ d ∈ D, ¬ G.Adj s d) : T.card ≤ 5 := by
  have hCross (s : Fin 67) (hs : s ∈ S) (t : Fin 67) (ht : t ∈ T) : ¬ G.Adj s t :=
    hMiss s hs t (hTsub ht)
  have hSafe : Safe G (S ∪ T) := by
    constructor
    · intro a ha b hb c hc hTri
      obtain ⟨hab,hac,hbc⟩ := hTri
      rcases mem_union.mp ha with haS | haT <;>
        rcases mem_union.mp hb with hbS | hbT <;>
        rcases mem_union.mp hc with hcS | hcT
      · exact hS haS hbS hab.ne hab
      · exact hS haS hbS hab.ne hab
      · exact hS haS hcS hac.ne hac
      · exact hCross a haS b hbT hab
      · exact hS hbS hcS hbc.ne hbc
      · exact hCross b hbS a haT hab.symm
      · exact hCross c hcS a haT hac.symm
      · exact hT.1 a haT b hbT c hcT ⟨hab,hac,hbc⟩
    · intro a ha b hb hab
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hS haS hbS hab.1.ne hab.1
      · exact hCross a haS b hbT hab.1
      · exact hCross b hbS a haT hab.1.symm
      · exact hT.2 a haT b hbT hab
  have hST : Disjoint S T := Finset.disjoint_left.mpr (fun z hzS hzT =>
    (Finset.disjoint_left.mp hDis hzS) (hTsub hzT))
  have hBound := hNo14 (S ∪ T) hSafe
  rw [card_union_of_disjoint hST,hS8] at hBound
  omega

#print axioms eight_independent_highs_disjoint_safe_low_bound
end Erdos151.Order67.AfterIsolation
