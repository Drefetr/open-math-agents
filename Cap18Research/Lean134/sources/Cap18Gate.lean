import Adaptive19
import HostBound
import CompareGraph
import PriceClosure19
import Lift

/-!
# Literal safe cap 18 fails at order 134

Neither the order-93 problem nor a lower bound on the Ramsey function
occurs in this theorem.  All graphs use their original labels.
-/
namespace Erdos151.Cap18
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

/-- Isolate the two structural inputs from the graph and arithmetic proof. -/
theorem no_cap18_134_of_floors {G : SimpleGraph (Fin 134)}
    (intrinsic : ∀ Q, Witness G Q → 19 ≤ order Q ∧ 16 ≤ exc Q)
    (h4 : G.CliqueFree 4) (cap : graphCap G 18) : False := by
  have floor (Q) (h : Witness G Q) : 16 ≤ exc Q := (intrinsic _ h).2
  obtain ⟨k,S,p,a,w,good,size,en,pay⟩ :=
    adaptive_walk19 h4 cap (fun _ h => (intrinsic _ h).1)
      floor (no_colourable134 cap)
  have upper : supportSize G ≤ 134 := by
    unfold supportSize gcount graphSupport
    exact (card_le_univ _).trans (by simp)
  apply terminal_close19 (W := graphWidth G) size upper en pay
  · intro u hu hl
    have tri := walk_triangle_rank (β := 16) h4 w (by decide) floor
    simpa using u.bound covers18 hu h4 cap tri hl
  · intro r t hr ht
    have cmp := terminal h4 cap w good r t hr ht
    rw [show 134 - (k+1) = 133 - k by omega] at cmp
    push_cast at cmp
    exact cmp

#print axioms no_cap18_134_of_floors

end Erdos151.Cap18
