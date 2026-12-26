import General93Data
import General93Row

/-! The 70-vertex exterior bound and the checked link inequalities exclude
the only support size left below 24 by `floor23_of_cap15`. -/

namespace Erdos151.GeneralLower.Order27

open SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates PaidDeletion
open scoped Classical

/-- A safe-set cap of fifteen at ambient order at least 93 forces every
minimal marked witness to have at least 24 supported vertices. -/
theorem floor24_of_cap15_from_93 {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 93 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15) : OrderFloor G 24 := by
  intro Q w
  have lower := floor23_of_cap15 lo k cap Q w
  by_contra! short
  have q : order Q = 23 := by omega
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have env := envelope94 (r := 1) k cap sub (fun _ h => minimum free w.2 h) (by omega)
  have top := top23_of_cap15 lo k cap w q
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  exact Link93.links23 Link93.smallCases Link93.tenCases (from_four (l.free free))
    (l.minimal w.2) (l.order_eq.symm.trans q) (small_copy_cap l top) (envelope_copy l env)

end Erdos151.GeneralLower.Order27
