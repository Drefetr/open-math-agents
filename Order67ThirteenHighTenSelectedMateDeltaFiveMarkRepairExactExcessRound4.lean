import Order67ThirteenHighTenSelectedMateDeltaFiveMarkSwapRepairMateRound4
/-! If the new mark shares the old mate, its old low contact decides the extra excess. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v z u b : Fin 67}
open Classical in
theorem thirteen_ten_deficient_mate_repaired_exact_excess_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ A, Safe G A → A.card ≤ 13)
    (hzK : z ∉ K) (huz : Bare G u z) (hzb : Bare G z b)
    (huHigh1 : bareContacts G (K ∩ H) u = 1) (huKcap : bareContacts G K u ≤ 2)
    (hvu : v ≠ u)
    (hI : G.IsIndepSet (↑(insert z (K.erase b) : Finset (Fin 67)))) (hI10 : (insert z (K.erase b)).card = 10)
    (hLocal : OrdinaryLocal G (insert z (K.erase b)))
    (hRaw : (∑ t ∈ insert z (K.erase b), bareDegree G t) = 72)
    (hvI : v ∉ insert z (K.erase b)) (hv7 : 7 ≤ bareContacts G (insert z (K.erase b)) v) :
    let I := insert z (K.erase b)
    bareContacts G (K \ H) u ≤ 1 ∧
      bareContacts G I u = 2 + bareContacts G (K \ H) u ∧
      (bareContacts G (K \ H) u = 1 →
        (∑ t ∈ (univ \ I) \ ({v,u} : Finset (Fin 67)), (bareContacts G I t - 2)) ≤ 3) := by
  intro I
  have hPart := bareContacts_partition (G := G) (I := K) (H := H) u
  have hOldLow : bareContacts G (K \ H) u ≤ 1 := by omega
  have hNew := thirteen_ten_mark_swap_repairs_mate_contacts_round4 hzK huz hzb huHigh1
  change bareContacts G I u = 2 + bareContacts G (K \ H) u at hNew
  have huI : u ∉ I := by
    intro huI
    have hzI : z ∈ I := mem_insert_self _ _
    exact hI huI hzI huz.1.ne huz.1
  refine ⟨hOldLow,hNew,?_⟩
  intro hOne
  have hu3 : 3 ≤ bareContacts G I u := by omega
  exact thirteen_ten_raw72_root_and_full_column_excess_round4 hG hNo14 hI hI10 hLocal hRaw hvI huI hvu hv7 hu3
#print axioms thirteen_ten_deficient_mate_repaired_exact_excess_round4
end
end Erdos151.Order67.ElevenHighThirteen
