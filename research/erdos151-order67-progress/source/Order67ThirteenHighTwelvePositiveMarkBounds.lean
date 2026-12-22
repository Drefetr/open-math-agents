import Order67ThirteenHighTwelveThreeMarkMaximumWidth
import Order67ThirteenHighTwelveMaximumMarkedSwap
import Order67ThirteenHighTwelveMarkedRowThirtyDoubleContacts
import Order67ThirteenHighTwelveMarkedBareRowDominates

/-! Maximum-set and ordinary low-contact constraints for every positive number of eight-spoke marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

def PositiveMarkBounds (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  let M := H.filter (fun z => spokes G H z = 8)
  (∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 →
    let k := (I ∩ M).card
    let w := (I ∩ H).card
    2*M.card ≤ 2+3*k ∧ 68+4*M.card ≤ 12*w+3*k ∧ 6 ≤ w ∧
    (M.card = 3 → 2 ≤ k ∧ 7 ≤ w) ∧ (2 ≤ M.card → k < M.card → 7 ≤ w) ∧
    ∀ x ∈ M \ I, 1 ≤ bareContacts G (I \ H) x ∧
      bareContacts G (I \ H) x + (∑ z ∈ I ∩ H, (7-spokes G H z)) +
      (∑ z ∈ lows H \ I, (bareContacts G I z-2)) + 2*M.card ≤ 4+3*k) ∧
  (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧
    ∀ x ∈ M \ I, 2 ≤ bareContacts G (I \ H) x) ∧
  (∀ x ∈ M, M.card ≤ 2 → ∀ e : LocalEndpoint.Endpoint G H (ManyHigh.bareRow G x), e.J.card ≤ 11) ∧
  ∀ x ∈ M, let C := (lows H).filter (Bare G x)
    let W := lows H \ C
    (∀ v ∉ C, ∃ l ∈ C, G.Adj v l) ∧ 30 ≤ (W.filter (fun l => 2 ≤ ordinaryContacts G C l)).card ∧
      76 ≤ ∑ l ∈ W, ordinaryContacts G C l

theorem positive_mark_bounds {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hg : ∀ z ∈ H, bareDegree G z ≤ 9+(7-spokes G H z)) : PositiveMarkBounds G H := by
  refine ⟨?_,?_,?_,?_⟩
  · intro I hI hn
    obtain ⟨hk,hw,h6,hk3,h7⟩ := positive_maximum_width_and_marks ctx hH ha h hI hn
    exact ⟨hk,hw,h6,fun hm => ⟨hk3 hm,three_mark_maximum_width_at_least_seven ctx hH ha hP h hm hI hn⟩,h7,
      marked_maximum_contact_bounds ctx hH ha hP h hI hn⟩
  · obtain ⟨I,hI,hn,hh,_⟩ := exists_maximum_with_two_contacts_per_omitted_mark ctx hH ha hP h
    exact ⟨I,hI,hn,hh⟩
  · intro x hx hm e
    exact at_most_two_marks_no_marked_bare_row_reaches_twelve ctx hH ha hP h hm
      (mem_filter.mp hx).1 (mem_filter.mp hx).2 e
  · intro x hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    exact ⟨marked_bare_row_dominates_all ctx hH ha h hxH hx8,
      (marked_row_thirty_double_low_contacts ctx hH ha h hg hxH hx8).2⟩

#print axioms positive_mark_bounds
end Erdos151.Order67.AfterIsolation
