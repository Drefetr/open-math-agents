import order67_lean.threshold.Threshold

/-! A client importing only the public assembly module. -/

open Erdos151.Order67 Erdos151.Order67.Threshold
open Finset SimpleGraph

example (n : ℕ) : Erdos151.H n =
    sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ S, G.IsNIndepSet k S} := rfl

example (n : ℕ) (J : SimpleGraph (Fin n)) (h3 : J.CliqueFree 3) :
    ∃ S, J.IsNIndepSet (Erdos151.H n) S := attainH J h3

example (G : SimpleGraph (Fin 67)) (hc : Adapters.Colourable (Adapters.Marks G)) :
    ∃ J : SimpleGraph (Fin 67), J.CliqueFree 3 ∧
      ∀ S : Finset (Fin 67), J.IsIndepSet S → Safe G S :=
  Threshold.compare G hc true

example : NoObstruction → 14 ≤ Erdos151.H 67 →
    ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → ∃ S, 14 ≤ S.card ∧ Safe G S :=
  fun ex lower _ h4 => safe_fourteen ex lower h4

example : NoObstruction → 14 ≤ Erdos151.H 67 →
    ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → G.cliqueTransversalNumber ≤ 53 :=
  fun ex lower _ h4 => transversal_le_53 ex lower h4

example : NoObstruction → Erdos151.H 67 = 14 →
    ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 := threshold67

#print Output
#print NoObstruction
#check @kept
#check @kept_safe
#check @attainH
#check @safe_of_colourable
#check @not_colourable_of_cap
#check @exclude_original
#check @close_of_noObstruction
#check @safe_fourteen
#check @transversal_le_53
#check @threshold67
