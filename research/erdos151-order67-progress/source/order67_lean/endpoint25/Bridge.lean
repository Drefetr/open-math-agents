import order67_lean.adapters.Graph
import order67_lean.endpoint25.Transport

/-! Transport the original finite-graph endpoint without any colouring input. -/
namespace Erdos151.Order67.Endpoint25

open Exterior41 (Host)
open Adapters (toSimple ofSimple highCountOn SafeOn)

/-- The historical theorem's statement in the adapter vocabulary. -/
def Safe25 : Prop :=
  ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → highCountOn G ≤ 25 →
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ SafeOn G T

theorem graphInterface :
    Interface (fun G : Host => toSimple G) ofSimple (fun G => G.CliqueFree 4)
      Adapters.Cap highCountOn Finset.card SafeOn :=
  ⟨Adapters.ofSimple_toSimple, Adapters.k4free_iff, Adapters.highCount_eq,
    Adapters.cap_iff, Adapters.cap_iff_no_fourteen⟩

theorem exclude25_of_safe (endpoint : Safe25) :
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  transport graphInterface endpoint

theorem exact_statement : Safe25 ↔ Through25 :=
  endpoint_iff graphInterface

end Erdos151.Order67.Endpoint25
