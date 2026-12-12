import Order67ThirteenHighTwelvePhysicalEnvelope

/-! Every nonbare ordinary low neighbour costs one enlargement move in a genuine probe. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence (retained)
open ManyHigh (bareRow)
open scoped Classical

theorem nonbare_low_probe {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x l : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hx : x ∈ H) (hg : 7 ≤ bareDegree G x)
    (hl : l ∉ H) (hadj : G.Adj x l) (hnb : ¬ Bare G x l) :
    let I := insert l (bareRow G x)
    ∃ e : Endpoint G H I,
      let S := e.J ∩ H
      let R := retained G H e.J x
      let U := (H \ e.J).erase x
      let d := bareContacts G S
      let r := bareDegree G x - e.steps - d x
      x ∉ e.J ∧ e.J.card = bareDegree G x + 1 + e.steps ∧
      ((e.J.card = 9 ∧ e.floor = 52) ∨ (e.J.card = 10 ∧ e.floor = 63) ∨
        (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84)) ∧
      bareContacts G H x ≤ d x + e.steps ∧ S.card ≤ d x + 2*e.steps ∧ r ≤ R.card ∧
      ∀ B : Fin 67 → ℕ, (∀ j ∈ H, 5 ≤ B j ∧ bareDegree G j ≤ B j) →
        (e.floor - 5*e.J.card) + (∑ j ∈ H, (d j-2)) +
        (bareDegree G x-e.steps-max 2 (d x)) +
        (∑ j ∈ U, (bareContacts G R j - (2-d j))) + e.lowExcess ≤ ∑ j ∈ S, (B j-5) := by
  intro I
  have hStart : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent x)
    (fun v hv hEdge => (mem_filter.mp hv).2.2 ⟨l,hadj.symm,hEdge⟩)
  have hSize : I.card = bareDegree G x + 1 := by
    change (insert l (bareRow G x)).card = _
    have hn : l ∉ bareRow G x := fun hh => hnb (mem_filter.mp hh).2
    rw [card_insert_of_notMem hn,TwelveHighUpper.bare_row_card]
  have hCut : I ∩ H = bareRow G x ∩ H := by ext z; simp +contextual [I,hl]
  have hN (z : Fin 67) (hz : z ∈ I) : G.Adj x z := by
    rcases mem_insert.mp hz with rfl|hb
    · exact hadj
    · exact (mem_filter.mp hb).2.1
  obtain ⟨e,ho,hs,hf,hold,hgrow,hret,_⟩ := actual_root_row ctx ha hx (show 7 ≤ I.card by omega)
    hStart hN (subset_insert _ _) hCut
  have hFloor : 5*e.J.card ≤ e.floor := by rcases hf with h|h|h|h <;> omega
  refine ⟨e,ho,by omega,hf,hold,hgrow,hret,?_⟩
  intro B hB
  have h := physical_envelope_budget ctx e B hB hFloor hx ho hret
  simpa only [physical_center_residual] using h

#print axioms nonbare_low_probe
end Erdos151.Order67.RankTwelveMask
