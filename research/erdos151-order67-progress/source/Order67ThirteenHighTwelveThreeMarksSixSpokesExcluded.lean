import Order67ThirteenHighTwelveThreeMarksSixSpokesPrivate
import Order67ThirteenHighTwelveThreeMarksSixSpokesPure
import Order67ThirteenHighTwelveMarkedTwoLargeHighs
import Order67ThirteenHighTwelveOriginalNineSevenAnchors
import Order67FiveMarkedRanksFoundation

/-! Three shared spokes at a mark cannot supply the pure highs in either possible terminal. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open scoped Classical

theorem rank_twelve_original_three_marks_six_spokes_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    (∀ z ∈ H, bareDegree G z ≤ 9) →
    (∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6) →
    (∀ z ∈ H, bareDegree G z = 9 → spokes G H z = 6) → False := by
  intro H hm hCap hSix hNine
  have hH : H.card = 13 := hc
  have hLow (l : Fin 67) (hl : l ∉ H) : bareDegree G l ≤ 5 := by
    by_contra! hBig
    exact hl (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ (H.filter (fun z => spokes G H z = 8)).card by omega)
  have hNoTen : TwelveHighUpper.eightTenHighs G H = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by
    have h9 := hCap z (mem_filter.mp hz).1
    have h10 := (mem_filter.mp hz).2.2
    omega)
  have hMP := FiveMarkedRanks.eight_spoke_low_purity hG hn hH hLow ctx.spokesCap (Or.inl ha) hNoTen
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (H.filter (fun z => spokes G H z = 8)).card)
  obtain ⟨f⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hN := marked_row_two_large_highs ctx hH ha (fun _ hz => (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2)
    h (mem_filter.mp hu).1 (mem_filter.mp hu).2 f
  obtain ⟨x,hx'⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hx := (mem_inter.mp (mem_filter.mp hx').1).2
  have h9 : bareDegree G x = 9 := (hCap x hx).antisymm (mem_filter.mp hx').2
  have h6 := hNine x hx h9
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  let S := e.J ∩ H
  let Q := S.filter (fun y => spokes G H y = 8 ∨ bareDegree G y = 9)
  have hQS : Q ⊆ S := filter_subset _ _
  have hPure (j : Fin 67) (hj : j ∈ Q) : ∀ l ∉ H, G.Adj j l → Bare G j l := by
    have hjH := (mem_inter.mp (hQS hj)).2
    rcases (mem_filter.mp hj).2 with h8|h9j
    · exact hMP j hjH h8
    · exact three_marks_six_spokes_nine_low_pure ctx hH ha h hCap hSix hm hjH h9j (hNine j hjH h9j)
  have hQBound : e.raw+e.markCount ≤ 5*e.J.card+3*e.width+Q.card := by
    have hEach (j : Fin 67) (hj : j ∈ S) : bareDegree G j + (if spokes G H j = 8 then 1 else 0) ≤
        8+(if spokes G H j = 8 ∨ bareDegree G j = 9 then 1 else 0) := by
      have hjH := (mem_inter.mp hj).2
      have hb := hCap j hjH
      by_cases h8 : spokes G H j = 8
      · simp [h8,marked_grade h j hjH h8]
      · by_cases h9j : bareDegree G j = 9 <;> simp [h8,h9j] <;> omega
    have hSum := sum_le_sum hEach
    have hM : S.filter (fun z => spokes G H z = 8) = e.J ∩ e.marks := by ext z; simp [S,Endpoint.marks,and_assoc]
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hM] at hSum
    simp only [sum_const,smul_eq_mul,mul_one] at hSum
    change (∑ z ∈ S, bareDegree G z) + e.markCount ≤ e.width*8 + Q.card at hSum
    have hLowCount := card_sdiff_add_card_inter e.J H
    change (e.J \ H).card + e.width = e.J.card at hLowCount
    have hRaw := ctx.raw_partition_bound e.J
    change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S, bareDegree G z at hRaw
    omega
  have hSmall (v : Fin 67) (hv : v ∈ e.marks) : (sharedMarkLows G H v).card ≤ 3 :=
    shared_mark_lows_card (mem_filter.mp hv).2 (three_marks_six_spokes_five_private ctx hH ha h hCap hSix
      (mem_filter.mp hv).1 (mem_filter.mp hv).2 hm)
  rcases three_marks_six_spokes_nine_endpoint ctx hH ha h hCap hSix hx h9 h6 e hm with h10|h11
  · obtain ⟨hen,hew,hek,hel,her⟩ := h10
    have hParts := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hParts
    change (e.marks \ e.J).card + e.markCount = (H.filter (fun z => spokes G H z = 8)).card at hParts
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (e.marks \ e.J).card)
    obtain ⟨hvM,hvJ⟩ := mem_sdiff.mp hv
    obtain ⟨hvH,hv8⟩ := mem_filter.mp hvM
    have hOff : v ∉ Q := fun hz => hvJ (mem_inter.mp (hQS hz)).1
    have hUse := selected_pure_shared_capacity h e hvH hv8 hQS hOff hPure
    change Q.card + (if v ∈ e.J then (sharedMarkLows G H v \ e.J).card else 0) ≤
      2*(sharedMarkLows G H v \ e.J).card + e.lowExcess at hUse
    rw [if_neg hvJ] at hUse
    obtain ⟨l,hlJ,hvl⟩ := e.isLocal.1 v hvJ
    have hlH : l ∉ H := fun hlH => (h.1 v hvH hv8).1 l hlH hvl
    have hbl := hMP v hvH hv8 l hlH hvl
    have hlBare : Bare G x l := by
      have hp := card_sdiff_add_card_inter e.J H
      change (e.J \ H).card + e.width = e.J.card at hp
      obtain ⟨hs,_,hr,_⟩ := e.bare_row_bounds
      have hEq : (e.J \ H).filter (Bare G x) = e.J \ H :=
        eq_of_subset_of_card_le (filter_subset _ _) (by change (e.J \ H).card ≤ e.retainedLow x; omega)
      have hlL : l ∈ e.J \ H := mem_sdiff.mpr ⟨hlJ,hlH⟩
      exact (mem_filter.mp (hEq.symm ▸ hlL)).2
    have hne : x ≠ v := by rintro rfl; omega
    have hlD : l ∈ sharedMarkLows G H v := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hlH⟩,hbl⟩,
        fun hp => hne ((mem_filter.mp hp).2.2 x hx hlBare)⟩
    have hPos : 0 < (sharedMarkLows G H v ∩ e.J).card := card_pos.mpr ⟨l,mem_inter.mpr ⟨hlD,hlJ⟩⟩
    have hD := card_sdiff_add_card_inter (sharedMarkLows G H v) e.J
    have hSmall' := hSmall v hvM
    omega
  · obtain ⟨hen,hew,hk,hel,her⟩ := h11
    have hPos : 0 < (e.J ∩ e.marks).card := by change 0 < e.markCount; omega
    obtain ⟨v,hv⟩ := card_pos.mp hPos
    obtain ⟨hvJ,hvM⟩ := mem_inter.mp hv
    obtain ⟨hvH,hv8⟩ := mem_filter.mp hvM
    have hvQ : v ∈ Q := mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,Or.inl hv8⟩
    have hUse := selected_pure_shared_capacity h e hvH hv8 ((erase_subset v Q).trans hQS)
      (notMem_erase v Q) (fun z hz => hPure z (mem_of_mem_erase hz))
    change (Q.erase v).card + (if v ∈ e.J then (sharedMarkLows G H v \ e.J).card else 0) ≤
      2*(sharedMarkLows G H v \ e.J).card + e.lowExcess at hUse
    rw [if_pos hvJ,card_erase_of_mem hvQ] at hUse
    have hD := (card_le_card (sdiff_subset : sharedMarkLows G H v \ e.J ⊆ sharedMarkLows G H v)).trans (hSmall v hvM)
    omega

#print axioms rank_twelve_original_three_marks_six_spokes_impossible
end Erdos151.Order67.AfterIsolation
