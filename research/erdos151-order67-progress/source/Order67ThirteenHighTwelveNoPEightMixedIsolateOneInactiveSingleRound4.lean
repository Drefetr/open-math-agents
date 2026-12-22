import Order67ThirteenHighTwelveNoPEightMixedIsolateOneInactiveCrossingRound4
/-! An inactive center leaves no deficit available for another single center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem EightMixedProbe.one_isolate_inactive_forces_single_edge_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q r : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (hrH : r ∈ H) (hr8 : spokes G H r ≠ 8) (hrp : r ≠ p) (hrq : r ≠ q)
    (hq0 : (noPMixedLeaves G H q).card = 0)
    (hr1 : (noPMixedLeaves G H r).card = 1) (hp6 : spokes G H p ≤ 6) :
    spokes G H p = 6 ∧ Bare G q p ∧ Bare G r p := by
  obtain ⟨hp6',hqpBare⟩ := K.one_isolate_inactive_center_forces_edge_round4 ctx hH hAlpha hP h8
    huH hu8 hpH hp8 hup hI1 hqH hq8 hqp hq0 hp6
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  let d : Fin 67 → Nat := fun t => 2 - (F t).card - (if Bare G t p then 1 else 0)
  have hqX : q ∈ X := mem_sdiff.mpr ⟨hqH,fun h => hq8 (mem_filter.mp h).2⟩
  have hrX : r ∈ X := mem_sdiff.mpr ⟨hrH,fun h => hr8 (mem_filter.mp h).2⟩
  have hqE : q ∈ X.erase p := mem_erase.mpr ⟨hqp,hqX⟩
  have hrE : r ∈ (X.erase p).erase q := mem_erase.mpr ⟨hrq,mem_erase.mpr ⟨hrp,hrX⟩⟩
  have hBudget := K.one_isolate_exterior_crossing_budget_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1
  change (7 - spokes G H p) + (∑ t ∈ X.erase p, d t) ≤ 2 at hBudget
  have hq0' : (F q).card = 0 := hq0
  have hqD : d q = 1 := by simp [d,hq0',hqpBare]
  have hErase := sum_erase_add (X.erase p) d hqE
  have hRest : (∑ t ∈ (X.erase p).erase q, d t) = 0 := by omega
  have hh := single_le_sum (s := (X.erase p).erase q) (f := d) (fun _ _ => Nat.zero_le _) hrE
  rw [hRest] at hh
  have hrD : d r = 0 := by omega
  have hr1' : (F r).card = 1 := hr1
  have hrBare : Bare G r p := by
    by_contra hn
    simp [d,hr1',hn] at hrD
  exact ⟨hp6',hqpBare,hrBare⟩
#print axioms EightMixedProbe.one_isolate_inactive_forces_single_edge_round4
end Erdos151.Order67
