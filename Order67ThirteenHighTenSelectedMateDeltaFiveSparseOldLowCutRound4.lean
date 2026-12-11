import Order67ThirteenHighTenSelectedMateDeltaFiveOldLowOutsideRootSwapRound4
/-! Three retained lows and a zero high cut give a three-incidence bound. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H I L : Finset (Fin 67)} {v : Fin 67}
open Classical in
theorem thirteen_ten_sparse_old_low_cut_round4
    (hLow3 : ((I.erase v) \ H).card = 3)
    (hHigh0 : ∀ t ∈ (I.erase v) ∩ H, bareContacts G L t = 0)
    (hLow1 : ∀ t ∈ (I.erase v) \ H, bareContacts G L t ≤ 1) :
    (∑ l ∈ L, bareContacts G (I.erase v) l) ≤ 3 := by
  let U := I.erase v
  have hHighSum : (∑ t ∈ U ∩ H, bareContacts G L t) = 0 := by
    apply sum_eq_zero
    intro t ht
    exact hHigh0 t ht
  have hLowSum : (∑ t ∈ U \ H, bareContacts G L t) ≤ 3 := by
    have hh := sum_le_sum hLow1
    change (∑ t ∈ U \ H, bareContacts G L t) ≤ ∑ _t ∈ U \ H, (1 : Nat) at hh
    change (U \ H).card = 3 at hLow3
    simpa [hLow3] using hh
  have hs := sum_sdiff (f := fun t => bareContacts G L t)
    (show U ∩ H ⊆ U from inter_subset_left)
  rw [sdiff_inter_self_left] at hs
  have hU : (∑ t ∈ U, bareContacts G L t) ≤ 3 := by omega
  rw [sum_bareContacts_comm] at hU
  exact hU
#print axioms thirteen_ten_sparse_old_low_cut_round4
end
end Erdos151.Order67.ElevenHighThirteen
