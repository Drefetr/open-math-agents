import LoadLedger
import Comparison20
import Intrinsic20

namespace Erdos151.Cap20
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {F : Finset (Fin 162)} {k q : ℕ} {p a U : ℤ}

theorem necessary_route162 (h4 : G.CliqueFree 4) (cap : graphCap G 20) :
    ∃ k F p a U, Ledger 20 20 16 G F k p a U ∧
      20+k ≤ supportSize G := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  obtain ⟨k,F,p,a,w,g,r,size,_,_⟩ :=
    adaptive_walk_route (by decide) (by decide) (by decide) h4 cap sz fl (no_colourable162 cap)
  let U := ∑ x ∈ univ \ F, inactiveAt G x
  have l : Ledger 20 20 16 G F k p a U := ⟨w,g,r,rfl⟩
  exact ⟨k,F,p,a,U,l,size⟩

#print axioms necessary_route162
end
end Erdos151.Cap20
