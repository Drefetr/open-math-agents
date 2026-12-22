import Order67ThirteenHighTwelveMarkedRowWidths
import Order67ThirteenHighTwelveAfterIsolationVerified

/-! Every local endpoint grown from an isolated marked row contains two distinct large-grade highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open scoped Classical

theorem marked_endpoint_contact_width {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hH : H.card = 13) (h : Conclusion G H) (e : Endpoint G H I)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ e.J)
    {y : Fin 67} (hy : y ∈ e.J ∩ H) : bareContacts G H y + e.width + 1 ≤ 13 := by
  have hSub : H.filter (Bare G y) ⊆ (H \ e.J).erase u := by
    intro z hz
    obtain ⟨hzH,hb⟩ := mem_filter.mp hz
    have hzu : z ≠ u := fun he => (h.1 u huH hu8).1 y (mem_inter.mp hy).2 (he ▸ hb.1.symm)
    exact mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,fun hzJ => e.independent (mem_inter.mp hy).1 hzJ hb.1.ne hb.1⟩⟩
  have ho : u ∈ H \ e.J := mem_sdiff.mpr ⟨huH,huJ⟩
  have hC := card_le_card hSub
  rw [card_erase_of_mem ho] at hC
  have hP := card_sdiff_add_card_inter H e.J
  rw [inter_comm] at hP
  change (H \ e.J).card + e.width = H.card at hP
  change bareContacts G H y ≤ (H \ e.J).card-1 at hC
  have hp := card_pos.mpr ⟨u,ho⟩
  omega

theorem marked_row_two_large_highs {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHi : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (e : Endpoint G H (bareRow G u)) :
    2 ≤ ((e.J ∩ H).filter (fun z => 9 ≤ bareDegree G z)).card := by
  let A := (e.J ∩ H).filter (fun z => 9 ≤ bareDegree G z)
  change 2 ≤ A.card
  have hub := marked_grade h u huH hu8
  obtain ⟨hn9,_,_,huJ,_,_,_,_,_⟩ := e.bare_row_support_bounds ctx hH ha hHi huH (by omega)
  obtain ⟨hnStep,hw,_,hRet⟩ := e.bare_row_bounds
  have hF := e.raw_root_floor ctx huH huJ
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + _ at hRaw
  have hP := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hP
  have hBy (d : Nat) (hD : ∀ z ∈ e.J ∩ H, bareDegree G z ≤ 8+d) :
      (∑ z ∈ e.J ∩ H, bareDegree G z) ≤ e.width*8 + A.card*d := by
    have hTerm (z : Fin 67) (hz : z ∈ e.J ∩ H) : bareDegree G z ≤ 8+(if 9 ≤ bareDegree G z then d else 0) := by
      have := hD z hz
      split <;> omega
    have hs := sum_le_sum hTerm
    rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul] at hs
    exact hs
  have h11 := hBy 3 (fun z hz => (h.2 z (mem_inter.mp hz).2).1)
  by_contra! hSingle
  rcases e.floor_cases hn9 ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩
  · omega
  · omega
  · omega
  · have h8 : 8 ≤ e.width := by omega
    have hNine := hBy 1 (by
      intro z hz
      have hCon := marked_endpoint_contact_width hH h e huH hu8 huJ hz
      have hG := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
      have hCut := (h.2 z (mem_inter.mp hz).2).2
      by_contra! hh
      have ht := hCut (by omega)
      omega)
    omega

theorem original_positive_marks_independent_large_pair {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    1 ≤ (H.filter (fun z => spokes G H z = 8)).card →
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ G.Adj x y ∧ 9 ≤ bareDegree G x ∧ 9 ≤ bareDegree G y := by
  intro H hm
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  obtain ⟨u,hu⟩ := card_pos.mp hm
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have h2 := marked_row_two_large_highs ctx hH ha (fun _ hv => (by decide : 5 ≤ 6).trans (mem_filter.mp hv).2)
    (original_graph_after_isolation hG hc hn ha hm) (mem_filter.mp hu).1 (mem_filter.mp hu).2 e
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h2
  obtain ⟨hxJH,hxg⟩ := mem_filter.mp hx
  obtain ⟨hyJH,hyg⟩ := mem_filter.mp hy
  exact ⟨x,(mem_inter.mp hxJH).2,y,(mem_inter.mp hyJH).2,hne,e.independent (mem_inter.mp hxJH).1 (mem_inter.mp hyJH).1 hne,hxg,hyg⟩

#print axioms marked_endpoint_contact_width
#print axioms marked_row_two_large_highs
#print axioms original_positive_marks_independent_large_pair
end Erdos151.Order67.AfterIsolation
