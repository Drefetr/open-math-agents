import Order67ThirteenHighTwelveLocalEndpoint
import Order67ThirteenHighTenJointCounts

/-! Ordinary starts with seven or more neighbours have no local terminal at order eight.
The statement applies at any independence number up to twelve, including a bare row
extended by an independent family of ordinary nonbare neighbours. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective)
open ManyHigh (bareRow)
open scoped Classical

theorem ordinary_probe_floor {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (h7 : 7 ≤ I.card)
    (hN : ∀ z ∈ I, G.Adj x z) (e : Endpoint G H I) :
    x ∉ e.J ∧ I.card ≤ ordinaryContacts G e.J x + e.steps ∧ 9 ≤ e.J.card ∧
    ((e.J.card = 9 ∧ e.floor = 52) ∨ (e.J.card = 10 ∧ e.floor = 63) ∨
     (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84)) ∧
    e.floor ≤ effective G e.J := by
  have hR := e.retains_contacts I Subset.rfl
  have hContacts : (I ∩ e.J).card ≤ ordinaryContacts G e.J x := card_le_card (fun z hz =>
    mem_filter.mpr ⟨(mem_inter.mp hz).2,hN z (mem_inter.mp hz).1⟩)
  have hSize := e.size
  have hMax := e.independent.card_le_indepNum.trans ha
  have hCenter : x ∉ e.J := by
    intro hx
    have hz : ordinaryContacts G e.J x = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun z hz => e.independent hx (mem_filter.mp hz).1 (mem_filter.mp hz).2.ne (mem_filter.mp hz).2)
    omega
  have hD (z : Fin 67) (_ : z ∈ e.J) : G.degree z ≤ 13 := by
    apply degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    rintro ⟨T,h14,hs⟩
    have := ctx.no14 T hs
    omega
  have hCost := RankTenJoint.ordinary_cost_bound (H := H) ctx.fourFree e.independent e.isLocal hD
  have hEx := single_le_sum (s := univ \ e.J) (f := fun z => ordinaryContacts G e.J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hCenter⟩)
  change ordinaryContacts G e.J x - 2 ≤ RankTenJoint.ordinaryExcess G e.J at hEx
  have h9 : 9 ≤ e.J.card := by omega
  refine ⟨hCenter,by omega,h9,?_,e.floor_le ctx⟩
  rcases (show e.J.card = 9 ∨ e.J.card = 10 ∨ e.J.card = 11 ∨ e.J.card = 12 by omega) with h|h|h|h <;>
    simp [Endpoint.floor,h]

#print axioms ordinary_probe_floor
end Erdos151.Order67.LocalEndpoint
