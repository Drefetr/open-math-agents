import Order67ThirteenHighTwelvePositiveProbeLows

/-! Produce the admissible physical row for a bare start or the same start enlarged by nonbare lows. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankElevenLowIncidence (retained)
open scoped Classical

theorem actual_root_row {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hx : x ∈ H) (h7 : 7 ≤ I.card)
    (hStart : G.IsIndepSet I) (hN : ∀ z ∈ I, G.Adj x z)
    (hBare : bareRow G x ⊆ I) (hHigh : I ∩ H = bareRow G x ∩ H) :
    ∃ e : Endpoint G H I,
      let S := e.J ∩ H
      let U := (H \ e.J).erase x
      let R := retained G H e.J x
      let d := bareContacts G S
      let r := bareDegree G x - e.steps - d x
      x ∉ e.J ∧ e.J.card = I.card + e.steps ∧
      ((e.J.card = 9 ∧ e.floor = 52) ∨ (e.J.card = 10 ∧ e.floor = 63) ∨
        (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84)) ∧
      bareContacts G H x ≤ d x + e.steps ∧ S.card ≤ d x + 2*e.steps ∧ r ≤ R.card ∧
      e.floor + (d x + r - 2) + (∑ j ∈ U, (d j - 2)) +
        (∑ j ∈ U, (bareContacts G R j - (2-d j))) + e.lowExcess ≤ e.raw := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) hStart
  obtain ⟨hOut,_,_,hFloor,_⟩ := LocalEndpoint.ordinary_probe_floor ctx ha h7 hN e
  refine ⟨e,?_⟩
  intro S U R d r
  have hRet := e.retains_contacts (bareRow G x) hBare
  have hCard : (bareRow G x).card = bareDegree G x := TwelveHighUpper.bare_row_card x
  have hinter : (bareRow G x ∩ e.J).card = bareContacts G e.J x := by
    apply congrArg card
    ext z
    simp [bareRow,bareContacts,and_comm]
  have hParts := bareContacts_partition (G := G) (I := e.J) (H := H) x
  change R.card + d x = bareContacts G e.J x at hParts
  have hr : r ≤ R.card := by dsimp [r]; omega
  let A := bareRow G x ∩ H
  have hA : A = H.filter (Bare G x) := by ext z; simp [A,bareRow,and_comm]
  have hMap : A ∩ e.J = S.filter (Bare G x) := by
    ext z; simp [hA,S,and_assoc,and_left_comm,and_comm]
  have hLen : A.card = bareContacts G H x := congrArg Finset.card hA
  have hSub : A ⊆ I := inter_subset_left.trans hBare
  have hLost := (card_le_card (sdiff_subset_sdiff_left e.J hSub)).trans
    (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  have hCut := card_sdiff_add_card_inter A e.J
  rw [hMap] at hCut
  change (A \ e.J).card + d x = A.card at hCut
  have hWidth := e.high_growth
  rw [hHigh] at hWidth
  change S.card + (A \ e.J).card ≤ A.card + 2*e.steps at hWidth
  exact ⟨hOut,e.size,hFloor,by omega,by omega,hr,physical_probe_budget ctx e hx hOut hr⟩

#print axioms actual_root_row
end Erdos151.Order67.RankTwelveMask
