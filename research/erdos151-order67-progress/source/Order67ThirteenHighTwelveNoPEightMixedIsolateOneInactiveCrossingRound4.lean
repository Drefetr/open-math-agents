import Order67ThirteenHighTwelveNoPEightMixedIsolateOneDoubleCrossingRound4
/-! An inactive center consumes a crossing from each low-spoke center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem EightMixedProbe.one_isolate_inactive_center_forces_edge_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (hq0 : (noPMixedLeaves G H q).card = 0) (hp6 : spokes G H p ≤ 6) :
    spokes G H p = 6 ∧ Bare G q p := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  let d : Fin 67 → Nat := fun t => 2 - (F t).card - (if Bare G t p then 1 else 0)
  have hqX : q ∈ X := mem_sdiff.mpr ⟨hqH,fun h => hq8 (mem_filter.mp h).2⟩
  have hqE : q ∈ X.erase p := mem_erase.mpr ⟨hqp,hqX⟩
  have hBudget := K.one_isolate_exterior_crossing_budget_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1
  change (7 - spokes G H p) + (∑ t ∈ X.erase p, d t) ≤ 2 at hBudget
  have hh := single_le_sum (s := X.erase p) (f := d) (fun _ _ => Nat.zero_le _) hqE
  have hq0' : (F q).card = 0 := hq0
  by_cases he : Bare G q p
  · have hd : d q = 1 := by simp [d,hq0',he]
    refine ⟨?_,he⟩
    omega
  · have hd : d q = 2 := by simp [d,hq0',he]
    omega
#print axioms EightMixedProbe.one_isolate_inactive_center_forces_edge_round4
end Erdos151.Order67
