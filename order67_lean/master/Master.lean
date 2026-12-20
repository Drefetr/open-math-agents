import order67_lean.master.Endpoint
import order67_lean.master.Circulant
import order67_lean.threshold.Threshold
import order67_lean.endpoint25.Bridge

/-! The n = 67 instance of the K₄-free variant of Erdős 151.
There is no appeal to an open conjecture or to any all-orders theorem. -/
namespace Erdos151.Order67.Master
open SimpleGraph

theorem of_upper (exclude : Threshold.NoObstruction) (upper : Erdos151.H 67 ≤ 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 := by
  apply (exists_safe_iff_transversal_le h4 (Threshold.H_le 67)).mp
  by_cases good : Threshold.Colourable G
  · obtain ⟨S,h,s⟩ := Threshold.safe_of_colourable good
    exact ⟨S,h.ge,s⟩
  by_cases safe : ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S
  · obtain ⟨S,h,s⟩ := safe
    exact ⟨S,upper.trans h,s⟩
  exact (Threshold.close_of_noObstruction exclude h4
    ((Adapters.cap_iff_no_fourteen G).mpr safe) good).elim

/-- The explicit circulant discharges the only Ramsey premise. -/
theorem master67_of_reduced (endpoint : ReducedEndpoint)
    (catalogues : Local) (original : Lower) (local28 : Local28 catalogues)
    (h33 : At33) (h34 : At34) (h35to39 : Terminal)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  of_upper (coreReduced catalogues endpoint original local28 h33 h34 h35to39) upper67 G h4

/-- No separate low endpoint, trimming, or large-support payment premise.
All contact conditions are on hosts after signing and completion. -/
theorem master67 (catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)
    (h33 : At33) (h34 : At34) (h35to39 : Terminal)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  of_upper (coreReduced catalogues (endpoint catalogues lower.nine lower.ten) lower
    local28 h33 h34 h35to39) upper67 G h4

/-- The historical endpoint also applies to the completed graph. -/
theorem master67_of_safe25 (endpoint : Endpoint25.Safe25)
    (catalogues : Local) (original : Lower) (local28 : Local28 catalogues)
    (h33 : At33) (h34 : At34) (h35to39 : Terminal)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  of_upper (noObstruction catalogues (Endpoint25.exclude25_of_safe endpoint)
    original local28 h33 h34 h35to39) upper67 G h4

/-- A numerical bound of 53 instead uses the other Ramsey inequality. -/
theorem bound53 (lower : 14 ≤ Erdos151.H 67) (endpoint : Endpoint25.Safe25)
    (catalogues : Local) (original : Lower) (local28 : Local28 catalogues)
    (h33 : At33) (h34 : At34) (h35to39 : Terminal)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 53 :=
  Threshold.transversal_le_53 (noObstruction catalogues (Endpoint25.exclude25_of_safe endpoint)
    original local28 h33 h34 h35to39) lower h4

end Erdos151.Order67.Master
