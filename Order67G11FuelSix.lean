import Order67G11Fuel
import Order67G11RepairSix
import Order67G11TripleCover

/-! At a low vertex of degree thirteen, either the remaining clipped
price pays an extra unit, the raw price pays six, or the reverse
contacts pay six. No restriction on the high contacts is needed. -/
namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Triple (clipped debit lowSlack outgoing)
open scoped Classical

theorem active_six (G : SimpleGraph (Fin 67)) (L : ∀ y, SharedRoot G y 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 26) (v : Fin 67)
    (b : bareDegree G v ≤ 5) (d : G.degree v = 13)
    (raw : rawSupply G L v ≤ 191)
    (clip : clipped G L v ≤ 186 + lowSlack G v + debit G v) :
    6 ≤ outgoing G v := by
  have bound : rawSupply G L v ≤ 186 + 2*excess G v := by
    have hi : rawSupply G L v + bareSlack G v + debit G v ≤
        clipped G L v + 2*(∑ x ∈ outsiderSet G v ∩ highSet G, (contactB G v x - 2)) :=
      transfer_clip G L hc v
    have sub : outsiderSet G v ∩ highSet G ⊆ coverOutsiders G v := by
      rw [cover_outsiders_eq_outsiderSet]
      exact inter_subset_left
    have le : (∑ x ∈ outsiderSet G v ∩ highSet G, (contactB G v x - 2)) ≤ excess G v :=
      sum_le_sum_of_subset sub
    rw [lowSlack,if_pos (by omega)] at clip
    omega
  have seen : _ ≤ rawSupply G L v := charged G L v
  have exactFee := (paid G h4 cap v d (seen.trans bound)).1
  have few : excess G v ≤ 2 := by omega
  rw [outgoing,if_pos (by omega)]
  rcases split_repairs G L h4 cap v d bound with all|pay
  · obtain ⟨p,X,ends,H⟩ := PrivatePath.actual G L h4 cap v d bound all
    exact (PrivatePath.impossible_small H b few).elim
  exact pay

#print axioms active_six
end Erdos151.Order67.G11.Repair
