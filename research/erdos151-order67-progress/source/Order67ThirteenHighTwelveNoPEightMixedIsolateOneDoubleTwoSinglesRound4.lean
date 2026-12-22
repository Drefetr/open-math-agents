import Order67ThirteenHighTwelveNoPEightMixedIsolateOneSingleAccountingRound4
/-! A double center must meet at least two single centers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_double_two_single_contacts_round4
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hp2 : (noPMixedLeaves G H p).card = 2)
    (hS3 : S.card = 3) (hSX : S ⊆ H \ (H.filter fun x => spokes G H x = 8))
    (hS1 : ∀ q ∈ S, (noPMixedLeaves G H q).card = 1) :
    2 ≤ bareContacts G S p := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := noPMixedLeaves G H
  have hp2' : (F p).card = 2 := hp2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (F p).card)
  have huU := (mem_filter.mp hu).1
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hup := flipBare (mem_filter.mp hu).2
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup.1
  have hp6 := ((K.one_isolate_leaf_grade_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1).2 hp2).2.2.2
  have hBudget := K.one_isolate_exterior_crossing_budget_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1
  have hSub : S ⊆ X.erase p := by
    intro q hq
    have hqX := hSX hq
    have hqp : q ≠ p := by
      intro he
      subst q
      have hh := hS1 p hq
      omega
    exact mem_erase.mpr ⟨hqp,hqX⟩
  have hAccount := no_p_eight_single_deficit_accounting_round4 (G := G) (F := F) (p := p)
    (c := 7 - spokes G H p) (b := 2) hSub hS1 hBudget
  omega
#print axioms no_p_eight_one_isolate_double_two_single_contacts_round4
end Erdos151.Order67
