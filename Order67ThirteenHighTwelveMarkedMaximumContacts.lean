import Order67ThirteenHighTwelveAfterIsolationNearMarked
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! Every omitted mark has an ordinary low witness in a maximum twelve, with an exact budget in terms of the selected marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem marked_maximum_contact_bounds {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∀ x ∈ M \ I, 1 ≤ bareContacts G (I \ H) x ∧
      bareContacts G (I \ H) x + (∑ z ∈ I ∩ H, (7 - spokes G H z)) +
      (∑ z ∈ ElevenHighThirteen.lows H \ I, (bareContacts G I z - 2)) + 2*M.card ≤
        4 + 3*(I ∩ M).card := by
  intro M x hx
  obtain ⟨hxM,hxI⟩ := mem_sdiff.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxM
  let e : Endpoint G H I := ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans ha.symm),.refl I⟩
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 z hz hc).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1)
  have hBound := e.isolated_budget ctx hH hIso hxH hxI
  rw [if_pos hx8] at hBound
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,e,hn]
  change e.floor + 2*M.card + bareContacts G (I \ H) x + _ + _ ≤ 5*I.card+26+2+3*(I ∩ M).card at hBound
  rw [hFloor,hn] at hBound
  have hMeet : ∃ y ∈ I, G.Adj x y := by
    by_contra! hMiss
    have ht := (indep_insert_of_misses hI hMiss).card_le_indepNum
    change (insert x I).card ≤ G.indepNum at ht
    rw [card_insert_of_notMem hxI,hn,ha] at ht
    omega
  obtain ⟨y,hy,hadj⟩ := hMeet
  have hyH : y ∉ H := fun hyH => (h.1 x hxH hx8).1 y hyH hadj
  have hb := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH ha hP hx8 hyH hadj
  refine ⟨card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hyH⟩,hb⟩⟩,?_⟩
  change 84 + 2*M.card + bareContacts G (I \ H) x + (∑ z ∈ I ∩ H, (7-spokes G H z)) +
    (∑ z ∈ ElevenHighThirteen.lows H \ I, (bareContacts G I z-2)) ≤ _ at hBound
  omega

theorem maximum_selects_a_mark_of_at_least_two {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let M := H.filter (fun z => spokes G H z = 8)
    2 ≤ M.card → 1 ≤ (I ∩ M).card := by
  intro M hm
  by_contra! hk
  have he := card_sdiff_add_card_inter M I
  rw [inter_comm] at he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M \ I).card by omega)
  obtain ⟨hp,hb⟩ := marked_maximum_contact_bounds ctx hH ha hP h hI hn x hx
  change _ + 2*M.card ≤ 4+3*(I ∩ M).card at hb
  omega

theorem at_most_two_marks_no_marked_bare_row_reaches_twelve {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card ≤ 2)
    {x : Fin 67} (hx : x ∈ H) (hc : spokes G H x = 8) (e : Endpoint G H (ManyHigh.bareRow G x)) :
    e.J.card ≤ 11 := by
  by_contra! hb
  have he := e.independent.card_le_indepNum.trans_eq ha
  have hn : e.J.card = 12 := by omega
  have hg := marked_grade h x hx hc
  obtain ⟨hs,_,hr,_⟩ := e.bare_row_bounds
  have hr4 : 4 ≤ e.retainedLow x := by omega
  have hxJ := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (show 0 < e.retainedLow x by omega)
  let M := H.filter (fun z => spokes G H z = 8)
  have hxM : x ∈ M \ e.J := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,hc⟩,hxJ⟩
  have hPart := card_sdiff_add_card_inter M e.J
  rw [inter_comm] at hPart
  have hPos := card_pos.mpr ⟨x,hxM⟩
  have hCap := (marked_maximum_contact_bounds ctx hH ha hP h e.independent hn x hxM).2
  change e.retainedLow x + _ + _ + 2*M.card ≤ 4+3*(e.J ∩ M).card at hCap
  change M.card ≤ 2 at hm
  omega

#print axioms marked_maximum_contact_bounds
#print axioms maximum_selects_a_mark_of_at_least_two
#print axioms at_most_two_marks_no_marked_bare_row_reaches_twelve
end Erdos151.Order67.AfterIsolation
