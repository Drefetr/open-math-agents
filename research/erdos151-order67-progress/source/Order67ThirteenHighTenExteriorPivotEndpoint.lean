import Order67ThirteenHighTenExteriorNineStart

/-! Exterior-row tests use an actual terminal that retains the pivot. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem at_most_two_contact_nine_start_terminal {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10) (hy : y∈H) (hb : 7≤bareDegree G y)
    (hi : G.IsIndepSet I) (h9 : I.card=9) (h2 : (I∩H).card≤2)
    (hRow : bareRow G y ⊆ I) (hadj : ∀ z∈I, G.Adj y z) :
    ∃ e : Endpoint G H I, e.J.card=10 ∧ e.width=4 ∧ I∩H ⊆ e.J ∧
      bareDegree G y + 30 ≤ ∑ z ∈ e.J∩H, bareDegree G z := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H:=H) hi
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (by omega : 7≤I.card) hadj e
  have hEnd := e.independent.card_le_indepNum.trans_eq ha
  have hSize := e.size
  have hWidth := e.high_growth
  have hContact := e.retains_contacts _ hRow
  have heq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hContact
  change bareDegree G y ≤ e.totalContacts y + e.steps at hContact
  have hFloor := e.raw_root_floor ctx hy hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J∩H, bareDegree G z at hRaw
  have hSum := sum_le_sum (s:=e.J∩H) (g:=fun _ => 10)
    (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hSum
  change (∑ z ∈ e.J∩H, bareDegree G z) ≤ e.width*10 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  have h10 : e.J.card=10 ∧ e.floor=63 := by rcases hf with h | h | h | h <;> omega
  have h4 : e.width=4 := by omega
  have hzero : ((I∩H) \ e.J).card=0 := by omega
  have hret : I∩H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  exact ⟨e,h10.1,h4,hret,by omega⟩

theorem eight_exterior_pivot_endpoint {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (h13 : H.card=13) (ha : G.indepNum=10) (hx : x ∈ H)
    (h8 : bareContacts G H x = 8) (hy : y ∈ H.filter (Bare G x))
    (caseY : (bareContacts G H y=2 ∧ bareDegree G y=9) ∨
      (bareContacts G H y=2 ∧ bareDegree G y=8 ∧ 7≤ordinaryContacts G (lows H) y-purity G y) ∨
      (bareContacts G H y=1 ∧ bareDegree G y=8 ∧ ordinaryContacts G (lows H) y-purity G y=7)) :
    let P := H.filter (Bare G x)
    ∃ (I : Finset (Fin 67)) (e : Endpoint G H I) (w : Fin 67),
      e.J.card=10 ∧ e.width=4 ∧ x∈e.J ∧ w∉e.J ∧
      H \ P = insert w (e.J∩H) ∧ bareDegree G y ≤ bareContacts G e.J y + 1 := by
  classical
  intro P
  obtain ⟨I,hI,h9,h2,hRow,hAdj⟩ := exterior_nine_start caseY
  have h7 : 7≤bareDegree G y := by rcases caseY with h|h|h <;> omega
  obtain ⟨e,h10,h4,hret,_⟩ := at_most_two_contact_nine_start_terminal ctx ha (mem_filter.mp hy).1 h7 hI h9 h2 hRow hAdj
  have hxJ : x ∈ e.J := hret (mem_inter.mpr ⟨hRow (mem_filter.mpr
    ⟨mem_univ _,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩),hx⟩)
  have hSub : e.J ∩ H ⊆ H \ P := by
    intro z hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨hzH,fun hzP => e.independent hxJ hzJ (mem_filter.mp hzP).2.1.ne (mem_filter.mp hzP).2.1⟩
  have hPc : P.card=8 := h8
  have hAc : (H \ P).card=5 := by rw [card_sdiff_of_subset (filter_subset _ _),h13,hPc]
  have hEc : (e.J∩H).card=4 := h4
  have hOne : ((H \ P) \ (e.J∩H)).card=1 := by rw [card_sdiff_of_subset hSub,hAc,hEc]
  obtain ⟨w,hw⟩ := card_eq_one.mp hOne
  have hwD : w∈(H \ P) \ (e.J∩H) := hw ▸ mem_singleton_self _
  obtain ⟨hwA,hwK⟩ := mem_sdiff.mp hwD
  have hwJ : w∉e.J := fun hm => hwK (mem_inter.mpr ⟨hm,(mem_sdiff.mp hwA).1⟩)
  have hEq : H \ P = insert w (e.J∩H) := by
    rw [← singleton_union,← hw,sdiff_union_of_subset hSub]
  have hC := e.retains_contacts (bareRow G y) hRow
  have heq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hC
  change bareDegree G y ≤ bareContacts G e.J y + e.steps at hC
  have hSize := e.size
  exact ⟨I,e,w,h10,h4,hxJ,hwJ,hEq,by omega⟩

#print axioms at_most_two_contact_nine_start_terminal
#print axioms eight_exterior_pivot_endpoint
end Erdos151.Order67.RankTenJoint