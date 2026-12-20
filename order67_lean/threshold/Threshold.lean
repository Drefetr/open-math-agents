import order67_lean.threshold.Attainment
import order67_lean.threshold.Comparison
import order67_lean.threshold.Residual

/-! From a good colouring to a safe set, and from the remaining graph
obstruction to the conditional order-67 threshold. -/

namespace Erdos151.Order67.Threshold

open Finset SimpleGraph

theorem safe_of_colourable {n : ℕ} {G : SimpleGraph (Fin n)} (hc : Colourable G) :
    ∃ S, S.card = Erdos151.H n ∧ Safe G S := by
  obtain ⟨J, h3, lift⟩ := compare G hc true
  obtain ⟨S, hS⟩ := attainH J h3
  exact ⟨S, hS.card_eq, lift S hS.isIndepSet⟩

variable {G : SimpleGraph (Fin 67)}

abbrev Capped (G : SimpleGraph (Fin 67)) : Prop := Adapters.Cap G

theorem safe_fourteen_of_colourable (lower : 14 ≤ Erdos151.H 67) (hc : Colourable G) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  obtain ⟨S, size, hs⟩ := safe_of_colourable hc
  exact ⟨S, size.symm ▸ lower, hs⟩

theorem not_colourable_of_cap (lower : 14 ≤ Erdos151.H 67) (cap : Capped G) :
    ¬ Colourable G := by
  intro hc
  obtain ⟨S, large, hs⟩ := safe_fourteen_of_colourable lower hc
  exact (by decide : ¬ 14 ≤ 13) (large.trans (cap S hs))

/-- Project-only assembly. The supplied contradiction is needed just for capped
noncolourable hosts. -/
theorem safe_fourteen_of_exclusion (lower : 14 ≤ Erdos151.H 67) (h4 : G.CliqueFree 4)
    (close : G.CliqueFree 4 → Capped G → ¬ Colourable G → False) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  by_contra h
  have cap : Capped G := (Adapters.cap_iff_no_fourteen G).mpr h
  exact close h4 cap (not_colourable_of_cap lower cap)

/-- Use the published adapters on the original host. The completed host
and its labelled witnesses stay in the relation API. -/
theorem close_of_noObstruction (exclude : NoObstruction) (h4 : G.CliqueFree 4)
    (cap : Capped G) (bad : ¬ Colourable G) : False := by
  apply exclude_original exclude (Adapters.ofSimple G) ((Adapters.k4free_iff G).mpr h4)
    ((Adapters.cap_iff G).mpr cap)
  exact fun hc => bad ((Adapters.marked_colourable_iff G).mp hc)

theorem safe_fourteen (exclude : NoObstruction) (lower : 14 ≤ Erdos151.H 67)
    (h4 : G.CliqueFree 4) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_exclusion lower h4 (close_of_noObstruction exclude)

theorem transversal_le_53 (exclude : NoObstruction) (lower : 14 ≤ Erdos151.H 67)
    (h4 : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp (safe_fourteen exclude lower h4)

/-- The equality, beyond its lower half, is used only to identify the target bound. -/
theorem threshold67 (exclude : NoObstruction) (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 := by
  have eq : 53 = 67 - Erdos151.H 67 := by rw [hH]
  exact eq ▸ transversal_le_53 exclude hH.ge h4

end Erdos151.Order67.Threshold
