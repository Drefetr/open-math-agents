import Order67ElevenAnchorPrivateMasks
import Order67ElevenAnchorReplayCounts

/-! Private-mask sizes count the physical cross contacts. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_private_mask_cross_cost
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (a : Fin 67) :
    crossContacts (G := G) I (residue (G := G) I) a =
      ∑ t ∈ privateGroup (G := G) I a,
        (maskFinset (n := z) (elevenPrivateMask f t)).card := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  have hComm : (∑ x ∈ R, (P.filter (G.Adj x)).card) =
      ∑ t ∈ P, (R.filter fun x => G.Adj x t).card := by
    simp only [Finset.card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  change (∑ x ∈ R, (P.filter (G.Adj x)).card) = _
  rw [hComm]
  apply sum_congr rfl
  intro t ht
  have h := eleven_anchor_residue_filter_card f (fun x => G.Adj x t)
  simpa [elevenPrivateMask, R] using h.symm

end Erdos151.Order67
