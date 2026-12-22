import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveLocalEndpointBudget

/-! The weighted tradeoff restricts narrow near-marked enlargements to three marks. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical

theorem narrow_near_marked_endpoint
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hn : 9 ≤ I.card) (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRet : 16 ≤ I.card + bareContacts G (I \ H) u) :
    ∃ e : Endpoint G H I, e.marks.card = 3 ∧ e.J.card = 12 ∧ e.width = 7 ∧
      e.markCount = 2 ∧ e.retainedLow u = 4 ∧ e.deficit = 0 ∧ e.lowExcess = 0 ∧ e.raw = 86 := by
  obtain ⟨e⟩ := exists_endpoint (H := H) hI
  have hSize := e.size
  have hW := e.high_growth
  let L := (I \ H).filter (Bare G u)
  have hKeep := e.retains_contacts L ((filter_subset _ _).trans sdiff_subset)
  have hLe : (L ∩ e.J).card ≤ e.retainedLow u := card_le_card (fun x hx => by
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxLow,hux⟩ := mem_filter.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxLow).2⟩,hux⟩)
  change 16 ≤ I.card + L.card at hRet
  have hr : 16 ≤ e.J.card + e.retainedLow u := by omega
  have hjw : e.width + 17 ≤ 2 * e.J.card := by omega
  have hJC := e.independent.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have hIso (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : bareContacts G H x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 x hx hx8).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1)
  have hCost := e.isolated_budget ctx hH hIso huH huJ
  rw [if_pos hu8] at hCost
  have hEx := e.raw_root_floor ctx huH huJ
  have hMono : e.retainedLow u ≤ e.totalContacts u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hRaw := future_probe_bound e.J h (marked_grade h) (ctx.raw_partition_bound e.J)
  have hFilter : (e.J ∩ H).filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp [Endpoint.marks,and_assoc]
  rw [hFilter] at hRaw
  change 3 * e.raw + 3 * e.markCount ≤ 15 * e.J.card + 12 * e.width + 2 * e.deficit at hRaw
  have hCoarse := independent_bare_sum_high_low_cap ctx.lowGrade (I := e.J) (r := 11)
    (fun x hx => (h.2 x (mem_inter.mp hx).2).1)
  change e.raw ≤ 5 * (e.J \ H).card + 11 * e.width at hCoarse
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have huU : u ∈ e.marks := mem_filter.mpr ⟨huH,hu8⟩
  have hSub : e.J ∩ e.marks ⊆ e.marks.erase u := fun x hx =>
    mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hK := card_le_card hSub
  rw [card_erase_of_mem huU] at hK
  change e.markCount ≤ e.marks.card - 1 at hK
  have hm : 1 ≤ e.marks.card := card_pos.mpr ⟨u,huU⟩
  have hFloor := e.floor_cases (by omega) hAlpha
  exact ⟨e,by rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega⟩

theorem low_eight_with_seven_retained_dominates_of_mark_count_ne_three
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun x => spokes G H x = 8).card ≠ 3)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hI8 : I.card = 8) (hLow : ∀ x ∈ I, x ∉ H)
    (hSeven : 7 ≤ bareContacts G I u) : ∃ l ∈ I, G.Adj v l := by
  by_contra! hNo
  let K := insert v I
  have hvI : v ∉ I := fun hv => hLow v hv hvH
  have hK : G.IsIndepSet K := indep_insert_of_misses hI hNo
  have hK9 : K.card = 9 := by change (insert v I).card = 9; rw [card_insert_of_notMem hvI,hI8]
  have hKH : K ∩ H = {v} := by
    ext x
    simp only [K,mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hx => hLow x hx h.2),fun h => ⟨Or.inl h,h.symm ▸ hvH⟩⟩
  have hKL : K \ H = I := by
    ext x
    simp only [K,mem_sdiff,mem_insert]
    exact ⟨fun h => h.1.resolve_left (fun hx => h.2 (hx.symm ▸ hvH)),fun h => ⟨Or.inr h,hLow x h⟩⟩
  have hWidth : (K ∩ H).card + 17 ≤ 2 * K.card := by rw [hKH,card_singleton,hK9]
  have hRet : 16 ≤ K.card + bareContacts G (K \ H) u := by rw [hKL,hK9]; omega
  obtain ⟨e,he,_⟩ := narrow_near_marked_endpoint ctx hH hAlpha h huH hu8 hK hK9.symm.le hWidth hRet
  exact hm he

#print axioms narrow_near_marked_endpoint
#print axioms low_eight_with_seven_retained_dominates_of_mark_count_ne_three
end Erdos151.Order67.AfterIsolation
