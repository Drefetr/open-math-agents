import Order67ThirteenHighTwelveNoPSixMixedExists
import Order67ThirteenHighTwelveNoPSixBareMixedTerminalProfileRound4

/-! The marked-high purity and terminal budgets used in the zero-exception branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_six_all_marks_pure_of_no_exception
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hAll : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    ∀ u ∈ H, spokes G H u = 8 →
      bareDegree G u = 9 ∧ bareContacts G H u = 1 ∧ ∀ w, G.Adj u w → Bare G u w := by
  intro u hu hu8
  have hOne := hAll u hu hu8
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) u).2] at hCut
  refine ⟨by omega,hOne,?_⟩
  intro w huw
  by_cases hwH : w ∈ H
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareContacts G H u by omega)
    obtain ⟨hvH,huv⟩ := mem_filter.mp hv
    have he := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP
      hu hu8 hvH hwH huv huw
    exact he ▸ huv
  · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hu8 hwH huw

open Classical in
theorem rank_twelve_no_p_six_bare_edge_terminal_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
        ≤ 2 * (J ∩ U).card := by
  intro U
  obtain ⟨J,hJ,hLocal,hn,_,hvJ,ht,hr,hk,hd⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP hCount hu hu8 hv huv
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hFloor := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hn
  have hb := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hu huJ hFloor
  change 84 + U.card + bareContacts G (J \ H) u + (∑ x ∈ J ∩ H, (7 - spokes G H x)) +
    bareRemainingExcess G H J u +
    (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hb
  rw [show U.card = 6 from hCount,hn,hr,if_pos hu8] at hb
  change (J ∩ U).card ≤ 5 at hk
  change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤ 2 * (J ∩ U).card at hd
  exact ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,by omega,by omega⟩

open Classical in
theorem rank_twelve_no_p_six_mixed_four_geometry
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    {u v : Fin 67} (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J) (hv : v ∈ J ∩ H)
    (huv : Bare G u v) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 4 →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 8
      ≤ 2 * (J ∩ U).card →
    (∑ x ∈ J, bareDegree G x) = 88 ∧ bareRemainingExcess G H J u = 0 ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9 ∧ (spokes G H x = 7 ∨ spokes G H x = 8)) ∧
      (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) := by
  intro U hk hb
  have huH : u ∈ H := by
    by_contra hu
    have hLow := ctx.lowGrade u hu
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    omega
  have hvJ := (mem_inter.mp hv).1
  have hvH := (mem_inter.mp hv).2
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  change δ + bareRemainingExcess G H J u + _ + 8 ≤ 2 * (J ∩ U).card at hb
  have hd : δ + 8 ≤ 2 * (J ∩ U).card := by omega
  have hk' : (J ∩ U).card ≤ 5 := by omega
  have hp := (rank_twelve_no_p_six_bare_mixed_terminal_profile_round4 ctx hH hAlpha hP hCount
    huH hu8 hvH huv hJ hLocal hn hvJ ht hr hk' hd).2.2.2 hk
  change δ = 0 ∧ _ at hp
  refine ⟨hp.2.1,by omega,?_,?_⟩
  · intro x hx
    have hs := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    change _ ≤ δ at hs
    have hSp := ctx.spokesCap x (mem_inter.mp hx).2
    exact ⟨hp.2.2 x hx,by have := hp.1; omega⟩
  · intro y hy
    have hs := single_le_sum (s := (H \ J).erase u)
      (f := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
      (fun _ _ => Nat.zero_le _) hy
    by_cases hyU : y ∈ U <;> simp [hyU] at hs ⊢ <;> omega

#print axioms rank_twelve_no_p_six_all_marks_pure_of_no_exception
#print axioms rank_twelve_no_p_six_bare_edge_terminal_budget
#print axioms rank_twelve_no_p_six_mixed_four_geometry
end Erdos151.Order67
