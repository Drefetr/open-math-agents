import Order67ThirteenHighTwelveMarkedTwoLargeHighs
import Order67ThirteenHighTwelveNarrowMarkedIncidence

/-! Every full marked-row endpoint with three marks has two genuine (9,7) highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem three_marks_full_marked_row_two_nine_seven {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHi : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H) {u : Fin 67}
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (e : Endpoint G H (bareRow G u))
    (hm : e.marks.card = 3) (hn : e.J.card = 12) :
    e.markCount = 2 ∧ e.retainedLow u = 4 ∧ e.deficit = 0 ∧ e.lowExcess = 0 ∧
    (∀ z ∈ (e.J ∩ H) \ e.marks, spokes G H z = 7 ∧ bareDegree G z ≤ 9) ∧
    2 ≤ ((e.J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card := by
  have hub := marked_grade h u huH hu8
  obtain ⟨hSize,_,hRet,_⟩ := e.bare_row_bounds
  have hR : 4 ≤ e.retainedLow u := by omega
  have huJ : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (show 0 < e.retainedLow u by omega)
  have hIso (v : Fin 67) (hv : v ∈ H) (hs : spokes G H v = 8) : bareContacts G H v = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun z hz =>
      (h.1 v hv hs).1 z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1))
  have hB := e.isolated_budget ctx hH hIso huH huJ
  have hF : e.floor = 84 := by simp [Endpoint.floor,hn]
  rw [hF,hm,if_pos hu8,hn] at hB
  have hM : u ∈ e.marks := mem_filter.mpr ⟨huH,hu8⟩
  have hSub : e.J ∩ e.marks ⊆ e.marks.erase u := fun z hz =>
    mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
  have hk := card_le_card hSub
  rw [card_erase_of_mem hM,hm] at hk
  change e.markCount ≤ 2 at hk
  have hDef : e.deficit = 0 := by omega
  have hSeven (z : Fin 67) (hz : z ∈ (e.J ∩ H) \ e.marks) : spokes G H z = 7 ∧ bareDegree G z ≤ 9 := by
    obtain ⟨hzS,hzM⟩ := mem_sdiff.mp hz
    have hzH := (mem_inter.mp hzS).2
    have hs := ctx.spokesCap z hzH
    have hN8 : spokes G H z ≠ 8 := fun he => hzM (mem_filter.mpr ⟨hzH,he⟩)
    have hD := single_le_sum (s := e.J ∩ H) (f := fun z => 7-spokes G H z) (fun _ _ => Nat.zero_le _) hzS
    change 7-spokes G H z ≤ e.deficit at hD
    have hEq : spokes G H z = 7 := by omega
    exact ⟨hEq,by by_contra! hBig; have := (h.2 z hzH).2 hBig; omega⟩
  have hS : (e.J ∩ H).filter (fun z => 9 ≤ bareDegree G z) ⊆
      (e.J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) := by
    intro z hz
    obtain ⟨hzS,hLarge⟩ := mem_filter.mp hz
    have hNo : z ∉ e.marks := fun hzM => by
      have hh := marked_grade h z (mem_inter.mp hzS).2 (mem_filter.mp hzM).2
      omega
    obtain ⟨hs,hg⟩ := hSeven z (mem_sdiff.mpr ⟨hzS,hNo⟩)
    exact mem_filter.mpr ⟨hzS,Nat.le_antisymm hg hLarge,hs⟩
  exact ⟨by omega,by omega,hDef,by omega,hSeven,
    (marked_row_two_large_highs ctx hH ha hHi h huH hu8 e).trans (card_le_card hS)⟩

#print axioms three_marks_full_marked_row_two_nine_seven
end Erdos151.Order67.AfterIsolation
