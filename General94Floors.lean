import General94Witness
import WitnessOrder.Order23
import WitnessOrder.SmallDensity
import GeneralWitness16

/-!
## Witness floors in a cap-15 host at order 94 and above
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


variable {G : SimpleGraph (Fin n)}

theorem floor24_of_cap15 (lo : 94 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) : OrderFloor G 24 := by
  intro Q w
  have h := order_floor_cap15_94 lo k cap Q w
  by_contra! short
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  exact excludes_23 free w.2 (by omega) (envelope94 k cap sub
    (fun _ hx => minimum free w.2 hx) (by omega))

theorem floor18_small (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (lo : 24 ≤ order Q) (hi : order Q ≤ 27) : 18 ≤ exc Q := by
  have d := density_through_27 (Q := Q) (k.anti (fun _ _ e => (w.1 e).1)) w.2
    (fun i _ => cap_witness_top k cap w i) (by omega) hi
  rw [exc,Relabel.mass_size] at d ⊢
  omega

theorem floor16_of_cap15 (lo : 94 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) (w : Witness G Q) : 16 ≤ exc Q := by
  by_cases hi : order Q ≤ 27
  · exact le_trans (by decide) (floor18_small k cap w (floor24_of_cap15 lo k cap Q w) hi)
  exact witness_excess_sixteen k w (by omega)

end
end Erdos151.GeneralLower.Order27
