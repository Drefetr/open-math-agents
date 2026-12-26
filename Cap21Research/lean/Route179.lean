import TrialInterface
import Bid179
import Intrinsic20

namespace Erdos151.Cap21
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 179)} {F : Finset (Fin 179)} {k q : ℕ} {p a U : ℤ}

theorem necessary_route179 (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    ∃ k F p a U, Ledger 21 20 16 G F k p a U ∧
      20+k ≤ supportSize G := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  exact Trial.route (M:=model179) (by decide) (by decide) (by decide)
    h4 cap sz fl (no_colourable179 cap)

#print axioms necessary_route179
end
end Erdos151.Cap21
